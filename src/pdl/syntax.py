"""Tokenizer and parser for product definition language source text."""

import re
from collections.abc import Callable
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import NamedTuple, TypeVar

from .ground import THIS, quantifiers, terms
from .model import (
    TIME_ACTOR,
    And,
    Assertion,
    Atom,
    Binding,
    Call,
    Can,
    Change,
    Constant,
    Count,
    Declaration,
    Derivation,
    Design,
    DesignScreen,
    EntityDefinition,
    EnumDefinition,
    Eventually,
    Exists,
    ForAll,
    Formula,
    Function,
    Handling,
    Implies,
    InSet,
    Invariant,
    JointScenario,
    Law,
    Link,
    Machine,
    Module,
    Not,
    Or,
    Parameter,
    Predicate,
    Premise,
    Reaction,
    Reference,
    Request,
    Rule,
    Scenario,
    Screen,
    Term,
    TermDefinition,
    Transition,
    Unknown,
    is_number,
)

TOKEN_PATTERN = re.compile(
    r"(?P<space>\s+)"
    r"|(?P<comment>#[^\n]*)"
    r"|(?P<string>\"(?:[^\"\\]|\\.)*\")"
    r"|(?P<symbol>->|→|<=|>=|≤|≥|=>|⇒|!=|≠|\.\.|∧|∨|¬|∀|∃|∈|[{}(),:=|*<>.;?+&!@'])"
    r"|(?P<word>\w+)"
)
SYMBOL_ALIASES = {"→": "->", "≤": "<=", "≥": ">=", "⇒": "=>", "≠": "!=", "∧": "&", "∨": "|", "¬": "!"}
WORD_ALIASES = {"∀": "all", "∃": "some", "∈": "in"}
COMPARISON_OPERATORS = ("=", "!=", "<", "<=", ">", ">=")
FLIPPED = {"=": "=", "!=": "!=", "<": ">", "<=": ">=", ">": "<", ">=": "<="}
COUNT = "count"
LAW_OPERATORS = ("=", "<", ">", "<=", ">=")
TEXT_ATTRIBUTES = ("why", "stored", "after", "mixed", "source")
DESIGN_TEXT_ATTRIBUTES = (*TEXT_ATTRIBUTES, "note")
LINK_KINDS = ("shows", "triggers")
UNKNOWN_POLICIES = ("structure", "value")
UNKNOWN_ATTRIBUTES = ("label", "source", "provisional", "verified", "open")
UNKNOWN_FLAGS = ("verified", "open")
IMPORTED_KINDS = (
    "enum", "entity", "term", "actor", "action", "external", "permission", "unknown", "machine", "counter", "const", "assume", "event",
    "pred", "fun", "derive", "define",
)
LABELED = (TermDefinition, EnumDefinition, EntityDefinition, Declaration, Machine, Constant, Derivation, Screen, Request)
OUTCOMES = ("reject", "ignore", "accept")


Parsed = TypeVar("Parsed")


class PdlSyntaxError(Exception):
    def __init__(self, line: int, message: str, path: Path | None = None):
        super().__init__(f"line {line}: {message}")
        self.line = line
        self.message = message
        self.path = path


class Token(NamedTuple):
    kind: str
    value: str
    line: int


@dataclass
class Clause:
    line: int
    guard: list[Formula]
    kind: str
    target: str = ""
    effects: list[tuple[str, str, int]] = field(default_factory=list)
    updates: list[tuple[str, str]] = field(default_factory=list)
    changes: list[Change] = field(default_factory=list)
    actors: list[str] | None = None
    assumes: list[str] = field(default_factory=list)
    tag: str = ""
    applies: list[str] = field(default_factory=list)


@dataclass
class Block:
    line: int
    machine: str
    event: str
    actors: list[str]
    clauses: list[Clause]
    parameters: list[Parameter] = field(default_factory=list)

    @property
    def title(self) -> str:
        return f"{self.machine}.{self.event}" if self.machine else self.event


@dataclass
class Run:
    line: int
    name: str
    start: list[Formula]
    events: list[tuple[str, str]]
    expect: list[Formula]
    arguments: list[list[str]] = field(default_factory=list)


@dataclass
class TextEntry:
    line: int
    key: list[str]
    attributes: dict[str, str]


def tokenize(text: str, offset: int = 0) -> list[Token]:
    tokens: list[Token] = []
    position = 0
    line = offset + 1
    while position < len(text):
        match = TOKEN_PATTERN.match(text, position)
        if match is None:
            raise PdlSyntaxError(line, f"unexpected character {text[position]!r}")
        kind = match.lastgroup
        value = match.group()
        if kind == "string":
            tokens.append(Token("string", value[1:-1].replace('\\"', '"'), line))
        elif kind == "symbol" and value in WORD_ALIASES:
            tokens.append(Token("word", WORD_ALIASES[value], line))
        elif kind == "symbol":
            tokens.append(Token("symbol", SYMBOL_ALIASES.get(value, value), line))
        elif kind == "word":
            tokens.append(Token("word", value, line))
        line += value.count("\n")
        position = match.end()
    return tokens


def conjuncts(formula: Formula) -> list[Formula]:
    return list(formula.operands) if isinstance(formula, And) else [formula]


def source_states(condition: Formula, machine: Machine) -> list[str] | None:
    if isinstance(condition, Atom) and condition.left == machine.name and condition.operator == "=":
        return [condition.right]
    if isinstance(condition, Atom) and condition.left == machine.name and condition.operator == "!=":
        return [state for state in machine.states if state != condition.right]
    if isinstance(condition, InSet) and condition.left == machine.name:
        return condition.values
    # A compound guard with a misspelled state stays a condition, so the condition check reports the name.
    if isinstance(condition, Not):
        inner = source_states(condition.operand, machine)
        if inner is None or not set(inner) <= set(machine.states):
            return None
        return [state for state in machine.states if state not in inner]
    if isinstance(condition, (And, Or)) and condition.operands:
        parts = [source_states(operand, machine) for operand in condition.operands]
        if any(part is None or not set(part) <= set(machine.states) for part in parts):
            return None
        if isinstance(condition, Or):
            return [state for state in machine.states if any(state in part for part in parts if part is not None)]
        return [state for state in machine.states if all(state in part for part in parts if part is not None)]
    return None


def specialized(formula: Formula, machine: Machine, state: str) -> Formula | bool:
    """Returns the formula with every read of the machine itself, bare or through this, decided by the state that the clause leaves."""
    own = (machine.name, f"{THIS}.{machine.name}")
    if isinstance(formula, Atom) and formula.operator in ("=", "!="):
        for read, value in ((formula.left, formula.right), (formula.right, formula.left)):
            if read in own and value in machine.states:
                return (value == state) == (formula.operator == "=")
        return formula
    if isinstance(formula, InSet):
        if formula.left in own and set(formula.values) <= set(machine.states):
            return state in formula.values
        return formula
    if isinstance(formula, Not):
        inner = specialized(formula.operand, machine, state)
        return (not inner) if isinstance(inner, bool) else Not(inner)
    if isinstance(formula, (And, Or)):
        deciding = isinstance(formula, Or)
        parts = [specialized(operand, machine, state) for operand in formula.operands]
        if any(part is deciding for part in parts):
            return deciding
        kept = [part for part in parts if not isinstance(part, bool)]
        if not kept:
            return not deciding
        return kept[0] if len(kept) == 1 else type(formula)(kept)
    if isinstance(formula, Implies):
        premise = specialized(formula.premise, machine, state)
        conclusion = specialized(formula.conclusion, machine, state)
        if premise is False or conclusion is True:
            return True
        if premise is True:
            return conclusion
        if conclusion is False:
            return Not(premise) if not isinstance(premise, bool) else not premise
        assert not isinstance(premise, bool) and not isinstance(conclusion, bool)
        return Implies(premise, conclusion)
    if isinstance(formula, (ForAll, Exists)):
        # A scope and an enum hold at least one value, so a body that the state decides decides the quantifier.
        body = specialized(formula.body, machine, state)
        return body if isinstance(body, bool) else type(formula)(formula.variable, formula.enum, body)
    if isinstance(formula, Count):
        body = specialized(formula.body, machine, state)
        if isinstance(body, bool):
            return formula
        return Count(formula.variable, formula.enum, body, formula.operator, formula.bound)
    return formula


def state_conditions(conditions: list[Formula], machine: Machine, state: str) -> list[Formula] | None:
    """Returns the conditions of a clause in one source state, or None when they cannot hold there."""
    kept = []
    for condition in conditions:
        decided = specialized(condition, machine, state)
        if decided is False:
            return None
        if decided is not True:
            assert not isinstance(decided, bool)
            kept.append(decided)
    return kept


class Shorthand(NamedTuple):
    kind: str
    position: int
    tokens: list[Token]


def local_shorthands(tokens: list[Token]) -> dict[str, Shorthand]:
    """Returns the pred and fun definitions of a file by name, each with the position of its parameter list."""
    found: dict[str, Shorthand] = {}
    for position, token in enumerate(tokens[:-2]):
        named = tokens[position + 1].kind == "word" and tokens[position + 2].value == "("
        if token.kind == "word" and token.value in ("pred", "fun") and named:
            found.setdefault(tokens[position + 1].value, Shorthand(token.value, position + 2, tokens))
    return found


class Parser:
    def __init__(self, tokens: list[Token], imported: dict[str, Shorthand] | None = None):
        self.tokens = tokens
        self.index = 0
        self.temporal = False
        self.blocks: list[Block] = []
        self.requests: list[Block] = []
        self.runs: list[Run] = []
        self.texts: list[TextEntry] = []
        self.text_attributes = TEXT_ATTRIBUTES
        self.tags: dict[tuple[str, ...], list] = {}
        self.defaults: dict[str, Clause] = {}
        self.default_handlings: dict[str, list[Handling]] = {}
        self.named_texts: dict[str, int] = {}
        self.shorthands = {**(imported or {}), **local_shorthands(tokens)}
        self.arguments: dict[str, str] = {}
        self.expanding: list[str] = []
        self.declared: set[str] = set()
        self.foreign: list[tuple[int, str, str, str]] = []

    def peek(self, offset: int = 0) -> Token | None:
        position = self.index + offset
        return self.tokens[position] if position < len(self.tokens) else None

    def advance(self) -> Token:
        token = self.peek()
        if token is None:
            line = self.tokens[-1].line if self.tokens else 1
            raise PdlSyntaxError(line, "unexpected end of input")
        self.index += 1
        return token

    def at(self, value: str, offset: int = 0) -> bool:
        token = self.peek(offset)
        return token is not None and token.kind != "string" and token.value == value

    def accept(self, value: str) -> bool:
        if self.at(value):
            self.index += 1
            return True
        return False

    def expect(self, value: str) -> Token:
        token = self.advance()
        if token.kind == "string" or token.value != value:
            raise PdlSyntaxError(token.line, f"expected {value!r} but found {token.value!r}")
        return token

    def word(self) -> str:
        token = self.advance()
        if token.kind != "word":
            raise PdlSyntaxError(token.line, f"expected a name but found {token.value!r}")
        return token.value

    def string(self) -> str:
        token = self.advance()
        if token.kind != "string":
            raise PdlSyntaxError(token.line, f"expected a quoted string but found {token.value!r}")
        return token.value

    def number(self) -> int:
        token = self.advance()
        if token.kind != "word" or not is_number(token.value):
            raise PdlSyntaxError(token.line, f"expected a number but found {token.value!r}")
        return int(token.value)

    def name_or_star(self) -> str:
        return "*" if self.accept("*") else self.word()

    def comma_words(self) -> list[str]:
        words = [self.word()]
        while self.accept(","):
            words.append(self.word())
        return words

    def braced_words(self) -> list[str]:
        self.expect("{")
        words = [] if self.at("}") else self.comma_words()
        self.expect("}")
        return words

    def parenthesized_words(self) -> list[str]:
        self.expect("(")
        words = self.comma_words()
        self.expect(")")
        return words

    def assumptions(self) -> list[str]:
        return self.comma_words() if self.accept("assuming") else []

    def parameters(self) -> list[str]:
        self.expect("(")
        words = [] if self.at(")") else self.comma_words()
        self.expect(")")
        return words

    def apply(self, name: str, kind: str, body: Callable[[], Parsed]) -> Parsed:
        line = self.expect("(").line
        found, position, tokens = self.shorthands[name]
        if found != kind:
            raise PdlSyntaxError(line, f"{name} is a {found}, which cannot stand in the place of a {kind}")
        if name in self.expanding:
            raise PdlSyntaxError(line, f"{name} is defined in terms of itself")
        values = [] if self.at(")") else [self.path()]
        while self.accept(","):
            values.append(self.path())
        self.expect(")")
        saved = (self.tokens, self.index, self.arguments, self.temporal)
        self.tokens, self.index = tokens, position
        names = self.parameters()
        if len(names) != len(values):
            raise PdlSyntaxError(line, f"{name} takes {len(names)} arguments but is given {len(values)}")
        self.expect(":")
        self.arguments, self.temporal = dict(zip(names, values)), False
        self.expanding.append(name)
        expanded = body()
        self.expanding.pop()
        self.tokens, self.index, self.arguments, self.temporal = saved
        return expanded

    def path(self) -> str:
        names = [self.word()]
        if names[0] in self.shorthands and self.at("("):
            names = [self.apply(names[0], "fun", self.path)]
        elif names[0] in self.arguments:
            names = [self.arguments[names[0]]]
        while self.accept("."):
            names.append(self.word())
        return ".".join(names)

    def implication(self) -> Formula:
        premise = self.disjunction()
        if self.accept("=>"):
            return Implies(premise, self.implication())
        return premise

    def disjunction(self) -> Formula:
        operands = [self.conjunction()]
        while self.accept("|"):
            operands.append(self.conjunction())
        return operands[0] if len(operands) == 1 else Or(operands)

    def conjunction(self) -> Formula:
        operands = [self.unary()]
        while self.accept("&"):
            operands.append(self.unary())
        return operands[0] if len(operands) == 1 else And(operands)

    def unary(self) -> Formula:
        if self.accept("!"):
            return Not(self.unary())
        token = self.peek()
        if self.temporal and self.accept("can"):
            return Can(self.unary())
        if self.temporal and self.accept("eventually"):
            return Eventually(self.unary())
        if token is not None and token.kind == "word" and token.value in ("can", "eventually"):
            raise PdlSyntaxError(token.line, f"{token.value} is allowed only inside prop")
        for keyword, quantifier in (("all", ForAll), ("some", Exists)):
            if self.accept(keyword):
                variable = self.word()
                self.expect("in")
                domain = self.word()
                return quantifier(variable, domain, self.bound_body(variable))
        if self.accept("("):
            formula = self.implication()
            self.expect(")")
            return formula
        if token is not None and token.value in self.shorthands and self.shorthands[token.value].kind == "pred" and self.at("(", 1):
            return self.apply(self.word(), "pred", self.implication)
        if self.at_count():
            counted = self.count()
            operator = self.comparison()
            if self.at_count():
                raise PdlSyntaxError(self.advance().line, "count compares with a number, a constant, or a counter, not with another count")
            return Count(*counted, operator, self.path())
        left = self.path()
        if self.accept("in"):
            return InSet(left, self.braced_words())
        operator = self.comparison()
        if self.at_count():
            return Count(*self.count(), FLIPPED[operator], left)
        return Atom(left, operator, self.path())

    def at_count(self) -> bool:
        return self.at(COUNT) and self.at("(", 1)

    def comparison(self) -> str:
        token = self.advance()
        if token.kind == "string" or token.value not in COMPARISON_OPERATORS:
            raise PdlSyntaxError(token.line, f"expected a comparison or in but found {token.value!r}")
        return token.value

    def count(self) -> tuple[str, str, Formula]:
        self.expect(COUNT)
        self.expect("(")
        variable = self.word()
        self.expect("in")
        domain = self.word()
        body = self.bound_body(variable)
        self.expect(")")
        return variable, domain, body

    def bound_body(self, variable: str) -> Formula:
        line = self.expect(":").line
        outer = self.arguments
        if any(value.split(".")[0] == variable for name, value in outer.items() if name != variable):
            raise PdlSyntaxError(line, f"{variable} is bound in a definition that is also given {variable}")
        self.arguments = {name: value for name, value in outer.items() if name != variable}
        body = self.implication()
        self.arguments = outer
        return body

    def design(self) -> Design:
        self.expect("design")
        design = Design(name=self.word())
        self.text_attributes = DESIGN_TEXT_ATTRIBUTES
        while (token := self.peek()) is not None:
            if token.kind == "word" and token.value == "screen":
                self.design_screen(design)
            elif token.kind == "word" and token.value == "text":
                self.text(design)
            else:
                raise PdlSyntaxError(token.line, f"a design file holds only screens and a text block, not {token.value!r}")
        for entry in self.texts:
            self.place_design_text(design, entry)
        return design

    def design_screen(self, design: Design) -> None:
        line = self.expect("screen").line
        screen = DesignScreen(line, self.word())
        if self.accept("@"):
            screen.links += [Link(line, "opens", name) for name in self.comma_words()]
        self.expect("{")
        while not self.accept("}"):
            token = self.advance()
            if token.kind == "word" and token.value in LINK_KINDS:
                screen.links.append(self.link(token))
                while self.accept(","):
                    screen.links.append(self.link(token))
            elif token.kind == "word" and token.value == "assuming":
                screen.assumes += self.comma_words()
            else:
                raise PdlSyntaxError(token.line, f"screen {screen.name} takes shows, triggers, or assuming, not {token.value!r}")
        design.screens.append(screen)

    def link(self, keyword: Token) -> Link:
        path = self.path()
        if keyword.value == "triggers" and path.count(".") > 1:
            message = f"a screen triggers an event written as Machine.Event or as the name of an event without a machine, not {path}"
            raise PdlSyntaxError(keyword.line, message)
        return Link(keyword.line, keyword.value, path)

    def place_design_text(self, design: Design, entry: TextEntry) -> None:
        name = ".".join(entry.key)
        label = entry.attributes.get("label", "")
        note = entry.attributes.get("note", "")
        if entry.key == ["design"]:
            self.refuse_unused(entry, {"label"})
            design.label = label
            return
        screen = next((screen for screen in design.screens if screen.name == entry.key[0]), None)
        if screen is None:
            raise PdlSyntaxError(entry.line, f"text names {name}, which is not a screen of this design")
        if len(entry.key) == 1:
            self.refuse_unused(entry, {"label", "note"})
            screen.label, screen.note = label, note
            return
        path = ".".join(entry.key[1:])
        links = [link for link in screen.links if link.path == path]
        if not links:
            raise PdlSyntaxError(entry.line, f"text names {name}, which is not a link of screen {screen.name}")
        self.refuse_unused(entry, {"note"})
        for link in links:
            link.note = note

    def module(self) -> Module:
        if (token := self.peek()) is not None and self.at("design"):
            raise PdlSyntaxError(token.line, "a design file is not a module, so nothing imports it or builds it as one")
        self.expect("module")
        module = Module(name=self.word())
        statements = {
            "import": self.import_statement,
            "term": self.glossary,
            "actor": self.declaration,
            "action": self.declaration,
            "external": self.declaration,
            "permission": self.declaration,
            "permit": self.rule,
            "forbid": self.rule,
            "assume": self.premise,
            "define": self.binding,
            "inv": self.invariant,
            "prop": self.assertion,
            "fair": self.fairness,
            "pred": self.shorthand,
            "fun": self.shorthand,
            "law": self.law,
            "derive": self.derive,
            "screen": self.screen,
            "run": self.run,
            "unknown": self.unknown,
            "scope": self.scope,
            "const": self.constant,
            "text": self.text,
            "event": self.request,
            "on": self.reaction,
        }
        while (token := self.peek()) is not None:
            if token.kind != "word":
                raise PdlSyntaxError(token.line, f"unexpected {token.value!r}")
            statements.get(token.value, self.named)(module)
        self.finish(module)
        if not module.imports:
            self.place_texts(module)
        return module

    def named(self, module: Module) -> None:
        token = self.advance()
        name = token.value
        if self.accept("of"):
            entity = self.word()
            self.expect(":")
            self.machine(module, token.line, name, entity)
        elif self.accept("."):
            member = self.word()
            if self.accept(":"):
                self.counter(module, token.line, name, member)
            else:
                self.block(token.line, name, member)
        elif self.accept(":"):
            following = self.closing() + 1
            if self.at("{") and not any(self.at(keyword, following) for keyword in ("init", "final", "cyclic")):
                values = self.braced_words()
                if not values:
                    raise PdlSyntaxError(token.line, f"enum {name} needs at least one value")
                module.enums.append(EnumDefinition(token.line, name, values))
                module.definitions.append(("enum", name, token.line))
            else:
                self.machine(module, token.line, name, "")
        elif self.at("{") or self.at("key") or self.at("passive"):
            self.entity(module, token.line, name)
        else:
            raise PdlSyntaxError(token.line, f"unexpected {name!r}")

    def closing(self) -> int:
        offset = 0
        while self.peek(offset) is not None and not self.at("}", offset):
            offset += 1
        return offset

    def machine(self, module: Module, line: int, name: str, entity: str) -> None:
        machine = Machine(line, name, self.braced_words(), entity=entity)
        if self.accept("init"):
            machine.initial = self.word()
        if self.accept("cyclic"):
            machine.cyclic = True
        elif self.accept("final"):
            machine.terminals = self.braced_words()
        if self.accept("else"):
            self.defaults[name] = Clause(line, [], self.outcome(OUTCOMES[:2]), assumes=self.assumptions())
        module.machines.append(machine)
        module.definitions.append(("machine", name, line))

    def counter(self, module: Module, line: int, owner: str, name: str) -> None:
        low = self.number()
        if low != 0:
            raise PdlSyntaxError(line, f"counter {name} must start at 0")
        self.expect("..")
        maximum = self.word()
        machine = next((machine for machine in module.machines if machine.name == owner), None)
        if machine is None:
            self.foreign.append((line, f"counter {name}", owner, f"counter {name} is declared before its machine {owner}"))
            return
        machine.counters[name] = int(maximum) if is_number(maximum) else 0
        if not is_number(maximum):
            machine.counter_bounds[name] = maximum
        module.definitions.append(("counter", name, line))

    def event_parameters(self, line: int, title: str) -> list[Parameter]:
        if not self.accept("("):
            return []
        parameters: list[Parameter] = []
        while True:
            name = self.word()
            if name == THIS:
                raise PdlSyntaxError(line, f"parameter {name} of {title} takes the name that names the instance of a clause")
            if any(parameter.name == name for parameter in parameters):
                raise PdlSyntaxError(line, f"parameter {name} of {title} is declared twice")
            self.expect("in")
            parameters.append(Parameter(line, name, self.word() + ("?" if self.accept("?") else "")))
            if not self.accept(","):
                break
        self.expect(")")
        return parameters

    def block(self, line: int, machine: str, event: str) -> None:
        parameters = self.event_parameters(line, f"{machine}.{event}")
        actors = self.comma_words() if self.accept("@") else []
        self.expect("{")
        clauses = []
        while not self.accept("}"):
            clauses.append(self.clause(machine))
        self.blocks.append(Block(line, machine, event, actors, clauses, parameters))

    def request(self, module: Module) -> None:
        line = self.expect("event").line
        name = self.word()
        parameters = self.event_parameters(line, name)
        actors = self.comma_words() if self.accept("@") else []
        self.expect("{")
        clauses = []
        while not self.accept("}"):
            clauses.append(self.clause(""))
        self.requests.append(Block(line, "", name, actors, clauses, parameters))
        module.requests.append(Request(line, name, parameters=parameters))
        module.definitions.append(("event", name, line))

    def reaction(self, module: Module) -> None:
        line = self.expect("on").line
        first = self.word()
        machine, event = (first, self.word()) if self.accept(".") else ("", first)
        reaction = Reaction(line, machine, event)
        self.expect("{")
        while not self.accept("}"):
            token = self.peek()
            if token is not None and token.kind == "word" and token.value in ("else", *OUTCOMES):
                message = f"a reaction to {reaction.title} only adds changes, so it takes no {token.value}"
                raise PdlSyntaxError(token.line, message)
            clause = self.clause("")
            if clause.kind != "move":
                raise PdlSyntaxError(clause.line, f"a reaction to {reaction.title} only adds changes, so it takes no {clause.kind}")
            if not (clause.updates or clause.changes or clause.effects or clause.applies):
                message = f"a clause of the reaction to {reaction.title} names the changes that it adds"
                raise PdlSyntaxError(clause.line, message)
            if clause.actors is not None:
                message = f"a reaction to {reaction.title} happens in the step of that event, so its clauses name no actor"
                raise PdlSyntaxError(clause.line, message)
            if clause.effects or clause.applies:
                message = f"a reaction to {reaction.title} sets machines and var fields, so it sets no counter and applies no event"
                raise PdlSyntaxError(clause.line, message)
            transition = Transition(clause.line, "", "", event, [], "", clause.assumes, clause.guard)
            transition.updates = clause.updates
            transition.changes = clause.changes
            reaction.clauses.append(transition)
            if clause.tag:
                self.tags.setdefault((*((machine,) if machine else ()), event, clause.tag), []).append(transition)
        if not reaction.clauses:
            raise PdlSyntaxError(line, f"a reaction to {reaction.title} needs at least one clause")
        module.reactions.append(reaction)

    def clause(self, machine: str) -> Clause:
        token = self.peek()
        if token is None:
            owner = f"an event of {machine}" if machine else "an event without a machine"
            raise PdlSyntaxError(self.tokens[-1].line, f"{owner} is not closed")
        if self.accept("else"):
            clause = Clause(token.line, [], self.outcome(OUTCOMES))
            clause.tag = "else"
        else:
            if self.at("all") or self.at("some"):
                message = "a quantifier extends as far to the right as it can, so a guard that starts with one takes parentheses"
                raise PdlSyntaxError(token.line, message)
            guard = [] if self.at("=>") else conjuncts(self.disjunction())
            self.expect("=>")
            clause = Clause(token.line, guard, "move")
            if self.at("reject") or self.at("ignore"):
                clause.kind = self.outcome(OUTCOMES[:2])
            elif self.accept("accept"):
                # An accepted clause is a transition that changes nothing, so the machine stays in its state.
                pass
            else:
                self.update(clause, machine)
                while self.accept("&"):
                    self.update(clause, machine)
        if self.accept("@"):
            if clause.kind not in ("move", "accept"):
                raise PdlSyntaxError(clause.line, f"a {clause.kind} clause changes nothing, so it names no actor")
            clause.actors = self.comma_words()
        clause.assumes = self.assumptions()
        if self.accept("as"):
            clause.tag = self.word()
        return clause

    def outcome(self, choices: tuple[str, ...]) -> str:
        token = self.advance()
        if token.kind != "word" or token.value not in choices:
            expected = " or ".join(choices) if len(choices) < 3 else f"{', '.join(choices[:-1])}, or {choices[-1]}"
            raise PdlSyntaxError(token.line, f"expected {expected} but found {token.value!r}")
        return token.value

    def update(self, clause: Clause, machine: str) -> None:
        token = self.peek()
        line = clause.line if token is None else token.line
        if self.at("some"):
            raise PdlSyntaxError(line, "a change applies to every instance that all names, so a change cannot start with some")
        if self.at("all"):
            clause.changes.append(self.every_change())
            following = self.peek()
            if following is not None and self.at("&"):
                raise PdlSyntaxError(
                    following.line,
                    "a change for every instance extends to the end of the outcome, so it takes parentheses when another change follows it",
                )
            return
        if self.accept("("):
            if not self.at("all"):
                raise PdlSyntaxError(line, "parentheses in an outcome hold a change for every instance, which starts with all")
            clause.changes.append(self.every_change())
            self.expect(")")
            return
        if not self.at_change():
            # A name without a next value applies an imported event without a machine in the step of the clause.
            applied = self.path()
            if "." in applied:
                raise PdlSyntaxError(line, f"a clause applies an event without a machine by its name, not {applied}")
            clause.applies.append(applied)
            return
        name = self.path()
        self.expect("'")
        self.expect("=")
        value = self.path()
        if "." in name:
            clause.updates.append((name, value))
        elif "." in value:
            raise PdlSyntaxError(line, f"a clause copies the value of {value} into a var field of an instance, not into {name}")
        elif name == machine:
            clause.target = value
        elif self.accept("+"):
            if value != name:
                raise PdlSyntaxError(clause.line, f"{name}' must be {name} plus a number")
            clause.effects.append((name, "+", self.number()))
        elif is_number(value):
            clause.effects.append((name, "=", int(value)))
        else:
            clause.updates.append((name, value))

    def at_change(self) -> bool:
        offset = 0
        while (token := self.peek(offset)) is not None and token.kind == "word":
            if self.at("'", offset + 1):
                return True
            if not self.at(".", offset + 1):
                return False
            offset += 2
        return False

    def every_change(self) -> Change:
        line = self.expect("all").line
        variable = self.word()
        self.expect("in")
        entity = self.word()
        others: list[tuple[str, str]] = []
        while self.accept(","):
            other = self.word()
            if other == variable or any(other == bound for bound, _ in others):
                raise PdlSyntaxError(line, f"the change binds {other} twice")
            self.expect("in")
            others.append((other, self.word()))
        self.expect(":")
        nested = (
            "a change for every instance holds a single change, so it cannot hold another change for every instance,"
            " and a quantifier in its condition takes parentheses"
        )
        condition = None
        if not self.at_change():
            if self.at("all") or self.at("some"):
                raise PdlSyntaxError(line, nested)
            condition = self.disjunction()
            self.expect("=>")
        if self.at("all") or self.at("some"):
            raise PdlSyntaxError(line, nested)
        path = self.path()
        if path.split(".")[0] != variable or path.count(".") != 1:
            raise PdlSyntaxError(
                line, f"the change of all {variable} in {entity} sets a machine or a field of {variable}, written as {variable}.<name>"
            )
        self.expect("'")
        self.expect("=")
        return Change(variable, entity, path, self.path(), condition, others)

    def entity(self, module: Module, line: int, name: str) -> None:
        key = self.parenthesized_words() if self.accept("key") else []
        passive = self.accept("passive")
        fields: list[tuple[str, str]] = []
        fixed: list[str] = []
        starts: dict[str, str] = {}
        self.expect("{")
        while not self.accept("}"):
            field_name = self.word()
            self.expect(":")
            prefix = "list " if self.accept("list") else ""
            fields.append((field_name, prefix + self.word() + ("?" if self.accept("?") else "")))
            if self.accept("fixed"):
                fixed.append(field_name)
            elif self.accept("var"):
                self.expect("init")
                starts[field_name] = self.word()
            self.accept(",")
        module.entities.append(EntityDefinition(line, name, key, passive, fields, fixed=fixed, starts=starts))
        module.definitions.append(("entity", name, line))

    def import_statement(self, module: Module) -> None:
        line = self.expect("import").line
        module.imports.append((line, self.string()))

    def glossary(self, module: Module) -> None:
        line = self.expect("term").line
        for name in self.comma_words():
            module.terms.append(TermDefinition(line, name))
            module.definitions.append(("term", name, line))

    def declaration(self, module: Module) -> None:
        token = self.advance()
        first = True
        while True:
            declaration = Declaration(token.line, token.value, self.word())
            while token.value == "action":
                if self.accept("by"):
                    declaration.performed_by = self.parenthesized_words()
                elif self.accept("on"):
                    declaration.applies_to = self.parenthesized_words()
                else:
                    break
            module.declarations.append(declaration)
            module.definitions.append((token.value, declaration.name, token.line))
            if self.at("grants"):
                if token.value != "actor":
                    raise PdlSyntaxError(token.line, f"only an actor grants permissions, and {declaration.name} is not one")
                if not first:
                    raise PdlSyntaxError(token.line, "grants follows a single actor")
                self.advance()
                declaration.grants = self.comma_words()
                break
            if not self.accept(","):
                break
            first = False

    def rule(self, module: Module) -> None:
        token = self.advance()
        actor = self.name_or_star()
        action = self.name_or_star()
        resource = self.name_or_star()
        conditions = conjuncts(self.implication()) if self.accept(":") else []
        requires = self.word() if self.accept("requires") else ""
        rule = Rule(token.line, token.value, actor, action, resource, conditions, requires, "", self.assumptions())
        if self.accept("as"):
            self.tags.setdefault((self.word(),), []).append(rule)
        module.rules.append(rule)

    def named_formula(self, keyword: str) -> tuple[int, str]:
        line = self.expect(keyword).line
        name = self.word()
        self.expect(":")
        return line, name

    def shorthand(self, module: Module) -> None:
        kind = self.advance().value
        token = self.advance()
        names = self.parameters()
        self.expect(":")
        self.expanding.append(token.value)
        if kind == "pred":
            module.predicates.append(Predicate(token.line, token.value, names, self.implication()))
        else:
            module.functions.append(Function(token.line, token.value, names, self.path()))
        self.expanding.pop()
        module.definitions.append((kind, token.value, token.line))

    def premise(self, module: Module) -> None:
        line, name = self.named_formula("assume")
        formula = self.implication()
        module.premises.append(Premise(line, name, formula, assumes=self.assumptions()))
        module.definitions.append(("assume", name, line))

    def binding(self, module: Module) -> None:
        line = self.expect("define").line
        target = self.word()
        if self.accept("."):
            target += "." + self.word()
        self.expect("{")
        cases: list[tuple[Formula, str]] = []
        while not self.accept("else"):
            if self.at("}"):
                raise PdlSyntaxError(line, f"define {target} ends with else and the value that holds when no case does")
            if self.at("all") or self.at("some"):
                message = "a quantifier extends as far to the right as it can, so a case that starts with one takes parentheses"
                raise PdlSyntaxError(line, message)
            formula = self.disjunction()
            self.expect("=>")
            cases.append((formula, self.word()))
        otherwise = self.word()
        self.expect("}")
        module.bindings.append(Binding(line, target, cases, otherwise))
        # The enum or the field that a define binds keeps its own name, so the define takes a name of its own.
        module.definitions.append(("define", f"define {target}", line))

    def invariant(self, module: Module) -> None:
        line, name = self.named_formula("inv")
        formula = self.implication()
        module.invariants.append(Invariant(line, name, formula, assumes=self.assumptions()))
        module.definitions.append(("invariant", name, line))

    def assertion(self, module: Module) -> None:
        line, name = self.named_formula("prop")
        mode = "start" if self.at("eventually") else self.advance().value
        if mode not in ("always", "reachable", "start"):
            raise PdlSyntaxError(line, f"expected always, reachable, or eventually but found {mode!r}")
        self.temporal = True
        formula = self.implication()
        self.temporal = False
        module.assertions.append(Assertion(line, name, mode, formula, assumes=self.assumptions()))
        module.definitions.append(("assert", name, line))

    def fairness(self, module: Module) -> None:
        line = self.expect("fair").line
        machine = self.word()
        if not self.at("."):
            message = f"fair names an event written as Machine.Event, not {machine}, so an event without a machine takes no fair statement"
            raise PdlSyntaxError(line, message)
        self.expect(".")
        event = self.word()
        module.fair.append((line, machine, event, self.assumptions()))

    def term(self) -> Term:
        name = self.word()
        if self.accept("("):
            argument = self.term()
            self.expect(")")
            return Call(name, argument)
        self.expect(".")
        return Reference(name, self.word())

    def law(self, module: Module) -> None:
        line, name = self.named_formula("law")
        left = self.term()
        token = self.advance()
        if token.kind == "string" or token.value not in LAW_OPERATORS:
            raise PdlSyntaxError(token.line, f"expected a comparison but found {token.value!r}")
        right = self.term()
        module.laws.append(Law(line, name, left, token.value, right, "", self.assumptions()))

    def derive(self, module: Module) -> None:
        line = self.expect("derive").line
        name = self.word()
        self.expect("of")
        entity = self.word()
        if self.accept(":"):
            derivation = Derivation(line, name, entity, "", "", type=self.word() + ("?" if self.accept("?") else ""))
            self.expect("from")
            derivation.sources = [self.path()]
            while self.accept(","):
                derivation.sources.append(self.path())
        else:
            self.expect("from")
            source = self.word()
            self.expect("mixed")
            derivation = Derivation(line, name, entity, source, self.word())
        derivation.assumes = self.assumptions()
        module.derivations.append(derivation)
        module.definitions.append(("derive", name, line))

    def screen(self, module: Module) -> None:
        line = self.expect("screen").line
        name = self.word()
        if self.at("@") or self.at("{"):
            raise PdlSyntaxError(line, f"screen {name} is written in the form that only a design file holds")
        self.expect("of")
        entity = self.word()
        self.expect("shows")
        shows = [self.path()]
        while self.accept(","):
            shows.append(self.path())
        actors = self.comma_words() if self.accept("@") else []
        module.screens.append(Screen(line, name, entity, shows, assumes=self.assumptions(), actors=actors))
        module.definitions.append(("screen", name, line))

    def run(self, module: Module) -> None:
        line, name = self.named_formula("run")
        start = conjuncts(self.conjunction())
        self.expect("->")
        events: list[tuple[str, str]] = []
        arguments: list[list[str]] = []
        while not self.at("->"):
            first = self.word()
            events.append((first, self.word()) if self.accept(".") else ("", first))
            arguments.append(self.parenthesized_words() if self.at("(") else [])
            if not self.accept(","):
                break
        self.expect("->")
        self.runs.append(Run(line, name, start, events, conjuncts(self.conjunction()), arguments))

    def unknown(self, module: Module) -> None:
        line = self.expect("unknown").line
        policy = self.word()
        if policy not in UNKNOWN_POLICIES:
            raise PdlSyntaxError(line, f"unknown policy {policy} is not structure or value")
        identifier = self.word()
        attributes: dict[str, str] = {}
        self.expect("{")
        while not self.accept("}"):
            token = self.advance()
            key = token.value
            if token.kind != "word" or key not in UNKNOWN_ATTRIBUTES:
                raise PdlSyntaxError(token.line, f"unknown {identifier} does not take {key!r}")
            if key in attributes:
                raise PdlSyntaxError(token.line, f"unknown {identifier} gives {key} twice")
            value = self.advance()
            if key in UNKNOWN_FLAGS and (value.kind != "word" or value.value not in ("yes", "no")):
                raise PdlSyntaxError(value.line, f"{key} of unknown {identifier} must be yes or no")
            attributes[key] = value.value
        module.unknowns.append(Unknown(line, policy, identifier, attributes))
        module.definitions.append(("unknown", identifier, line))

    def scope(self, module: Module) -> None:
        line = self.expect("scope").line
        name = self.word()
        module.scopes[name] = self.number()
        module.scope_lines[name] = line

    def constant(self, module: Module) -> None:
        line = self.expect("const").line
        name = self.word()
        self.expect(":")
        low = self.number()
        self.expect("..")
        high = self.number()
        if low > high:
            raise PdlSyntaxError(line, f"the range of {name} is empty")
        module.constants.append(Constant(line, name, low, high, assumes=self.assumptions()))
        module.definitions.append(("const", name, line))

    def text(self, _: Module | Design) -> None:
        self.expect("text")
        self.expect("{")
        while not self.accept("}"):
            token = self.peek()
            if token is None:
                raise PdlSyntaxError(self.tokens[-1].line, "the text block is not closed")
            entry = TextEntry(token.line, self.path().split("."), {})
            while True:
                following = self.peek()
                if following is not None and following.kind == "string":
                    attribute = "label"
                elif following is not None and following.kind == "word" and following.value in self.text_attributes:
                    attribute = self.word()
                else:
                    break
                if attribute in entry.attributes:
                    named = "a label" if attribute == "label" else attribute
                    raise PdlSyntaxError(following.line, f"text gives {'.'.join(entry.key)} {named} twice")
                entry.attributes[attribute] = self.string()
            self.texts.append(entry)

    def finish(self, module: Module) -> None:
        for _, name, line in module.definitions:
            if name == TIME_ACTOR:
                raise PdlSyntaxError(line, f"{name} is the reserved actor for the passing of time, so nothing else takes the name")
            if name == COUNT:
                raise PdlSyntaxError(line, f"{name} counts the values for which a formula holds, so nothing else takes the name")
        machines = {}
        for machine in module.machines:
            machines.setdefault(machine.name, machine)
        self.declared = set(machines)
        for block in self.blocks:
            machine = machines.get(block.machine)
            if machine is None:
                message = f"machine {block.machine} of event {block.event} is not defined"
                self.foreign.append((block.line, f"event {block.event}", block.machine, message))
                continue
            if block.event not in machine.events:
                machine.events.append(block.event)
            if machine.parameters.get(block.event, block.parameters) != block.parameters:
                raise PdlSyntaxError(block.line, f"event {block.title} is declared again with other parameters")
            if block.parameters:
                machine.parameters[block.event] = block.parameters
            for clause in block.clauses:
                self.place(machine, block, clause)
            default = self.defaults.get(machine.name)
            if default is not None and all(clause.guard for clause in block.clauses):
                placed = len(machine.handlings)
                self.place(machine, block, default)
                self.default_handlings.setdefault(machine.name, []).extend(machine.handlings[placed:])
        for request, block in zip(module.requests, self.requests):
            for clause in block.clauses:
                self.place_request(request, block, clause)
        if not module.imports:
            self.refuse_foreign(module)
            self.place_runs(module)

    def place_runs(self, module: Module) -> None:
        """Places the runs once the module holds the imported events without a machine that a run can name."""
        for run in self.runs:
            self.place_run(module, run)

    def refuse_foreign(self, module: Module) -> None:
        if not self.foreign:
            return
        line, member, owner, message = min(self.foreign)
        if owner in {machine.name for machine in module.machines} - self.declared:
            message = (
                f"{member} of machine {owner} is refused, "
                "because the machine is imported and a module changes only the machines it declares"
            )
        raise PdlSyntaxError(line, message)

    def place_texts(self, module: Module) -> None:
        machines = {}
        for machine in module.machines:
            machines.setdefault(machine.name, machine)
        defined = {name for _, name, _ in module.definitions}
        for key, items in self.tags.items():
            if len(key) == 1 and key[0] in defined:
                raise PdlSyntaxError(items[0].line, f"rule tag {key[0]} repeats the name of a definition")
        # A parameter stands for a value wherever a clause of its event names it, so it cannot share a name that the clause could mean.
        values = {value for enum in module.enums for value in enum.values}
        values |= {state for machine in module.machines for state in machine.states}
        for block in (*self.blocks, *self.requests):
            for parameter in block.parameters:
                if parameter.name in defined:
                    raise PdlSyntaxError(block.line, f"parameter {parameter.name} of {block.title} repeats the name of a definition")
                if parameter.name in values:
                    message = f"parameter {parameter.name} of {block.title} repeats a value of an enum or a state of a machine"
                    raise PdlSyntaxError(block.line, message)
        for entry in self.texts:
            self.place_text(module, machines, entry)

    def refuse_rebinding(self, block: Block, clause: Clause) -> None:
        formulas = [*clause.guard, *(change.condition for change in clause.changes if change.condition is not None)]
        bound = {found.variable for formula in formulas for found in quantifiers(formula)}
        bound |= {name for change in clause.changes for name in (change.variable, *(other for other, _ in change.others))}
        for parameter in block.parameters:
            if parameter.name in bound:
                message = f"parameter {parameter.name} of {block.title} is bound again by a quantifier of the event"
                raise PdlSyntaxError(clause.line, message)

    def place(self, machine: Machine, block: Block, clause: Clause) -> None:
        self.refuse_rebinding(block, clause)
        sources: list[str] | None = None
        conditions = []
        for condition in clause.guard:
            chosen = source_states(condition, machine)
            if chosen is None:
                conditions.append(condition)
                continue
            sources = chosen if sources is None else [state for state in sources if state in chosen]
        placed = self.tags.setdefault((machine.name, block.event, clause.tag), []) if clause.tag else []
        actors = block.actors if clause.actors is None else clause.actors
        # A condition that reads the machine itself holds in some source states only, so each state takes its own conditions.
        by_state = {state: state_conditions(conditions, machine, state) for state in machine.states}
        reads = any(held != conditions for held in by_state.values())
        if clause.kind != "move":
            for state in ["*"] if sources is None and not reads else machine.states if sources is None else sources:
                held = conditions if state == "*" else by_state.get(state, conditions)
                if held is None:
                    continue
                handling = Handling(clause.line, clause.kind, state, block.event, "", clause.assumes, held)
                handling.actors = actors if clause.kind == "accept" else []
                machine.handlings.append(handling)
                placed.append(handling)
            return
        target = clause.target
        updates = []
        for path, value in clause.updates:
            if path in machine.counters:
                raise PdlSyntaxError(clause.line, f"{path}' must be a number or {path} plus a number")
            if machine.entity and path == f"this.{machine.name}" and target in ("", value):
                target = value
            else:
                updates.append((path, value))
        if any(parameter.name == target for parameter in block.parameters):
            raise PdlSyntaxError(clause.line, f"a clause sets {machine.name} to a state, not to parameter {target}")
        if "." in target:
            raise PdlSyntaxError(clause.line, f"a clause sets {machine.name} to a state, not to the value of {target}")
        for state in machine.states if sources is None else sources:
            held = by_state.get(state, conditions)
            if held is None:
                continue
            transition = Transition(clause.line, state, target or state, block.event, actors, "", clause.assumes, held, clause.effects)
            transition.updates = updates
            transition.changes = clause.changes
            transition.applies = clause.applies
            transition.stays = not target
            machine.transitions.append(transition)
            placed.append(transition)

    def place_request(self, request: Request, block: Block, clause: Clause) -> None:
        self.refuse_rebinding(block, clause)
        formulas = [*clause.guard, *(change.condition for change in clause.changes if change.condition is not None)]
        paths = [term for formula in formulas for term in terms(formula)] + [path for path, _ in clause.updates]
        if any(path.split(".")[0] == THIS for path in paths):
            message = f"event {request.name} belongs to no machine, so its clauses have no instance to name as this"
            raise PdlSyntaxError(clause.line, message)
        if clause.effects:
            raise PdlSyntaxError(clause.line, f"event {request.name} belongs to no machine, so its clauses set no counter")
        placed = self.tags.setdefault((request.name, clause.tag), []) if clause.tag else []
        actors = block.actors if clause.actors is None else clause.actors
        if clause.kind != "move":
            handling = Handling(clause.line, clause.kind, "*", request.name, "", clause.assumes, clause.guard)
            handling.actors = actors if clause.kind == "accept" else []
            request.handlings.append(handling)
            placed.append(handling)
            return
        transition = Transition(clause.line, "", "", request.name, actors, "", clause.assumes, clause.guard)
        transition.updates = clause.updates
        transition.changes = clause.changes
        transition.applies = clause.applies
        transition.stays = True
        request.transitions.append(transition)
        placed.append(transition)

    def place_run(self, module: Module, run: Run) -> None:
        def states(formulas: list[Formula]) -> dict[str, str]:
            result = {}
            for formula in formulas:
                if not isinstance(formula, Atom) or formula.operator != "=":
                    raise PdlSyntaxError(run.line, f"run {run.name} names each machine state as Machine = State")
                result[formula.left] = formula.right
            return result

        requests = {request.name for request in module.requests}
        bare = [event for machine, event in run.events if not machine]
        # A run that names only events without a machine replays them like a run of several machines.
        if len(bare) < len(run.events) or (bare and set(bare) <= requests):
            for event in bare:
                if event not in requests:
                    message = f"run {run.name} writes {event} without a machine, which only an event without a machine allows"
                    raise PdlSyntaxError(run.line, message)
            module.joint_scenarios.append(
                JointScenario(run.line, run.name, states(run.start), run.events, states(run.expect), run.arguments)
            )
            return
        start = states(run.start[:1])
        expect = states(run.expect)
        machine = next(iter(start))
        if list(expect) != [machine]:
            raise PdlSyntaxError(run.line, f"run {run.name} expects one state of {machine}")
        events = [event for _, event in run.events]
        module.scenarios.append(
            Scenario(run.line, run.name, machine, start[machine], events, expect[machine], run.start[1:], run.arguments)
        )

    def holds(self, owner: object, member: str) -> bool:
        if isinstance(owner, EnumDefinition):
            return member in owner.values
        if isinstance(owner, EntityDefinition):
            return member in dict(owner.fields)
        return isinstance(owner, Machine) and member in (*owner.states, *owner.events, *owner.counters)

    def refuse_unused(self, entry: TextEntry, allowed: set[str]) -> None:
        unused = ["a label" if name == "label" else name for name in entry.attributes if name not in allowed]
        if unused:
            raise PdlSyntaxError(entry.line, f"text gives {'.'.join(entry.key)} {', '.join(unused)}, which it does not take")

    def place_text(self, module: Module, machines: dict[str, Machine], entry: TextEntry) -> None:
        key = entry.key
        text = entry.attributes
        label = text.get("label", "")
        why = text.get("why", "")
        if key == ["module"]:
            self.refuse_unused(entry, {"label"})
            module.label = label
            return
        if tuple(key) in self.tags:
            clauses = all(isinstance(item, Transition) for item in self.tags[tuple(key)])
            self.refuse_unused(entry, {"why", "after", "source"} if clauses else {"why", "source"})
            for item in self.tags[tuple(key)]:
                item.why = why
                item.citation = text.get("source", "")
                if isinstance(item, Transition):
                    item.after = text.get("after", "")
            return
        candidates = [
            definition
            for group in (
                module.terms, module.enums, module.entities, module.declarations, module.machines, module.constants,
                module.derivations, module.screens, module.invariants, module.premises, module.assertions, module.requests,
            )
            for definition in group
            if definition.name == key[0]
        ]
        candidates += [law for law in module.laws if law.identifier == key[0]]
        if not candidates or len(key) > 2:
            raise PdlSyntaxError(entry.line, f"text names {'.'.join(key)}, which is not defined")
        if len(key) == 1:
            seen = self.named_texts.get(key[0], 0)
            self.named_texts[key[0]] = seen + 1
            owner = candidates[min(seen, len(candidates) - 1)]
            unused = [name for name in text if name not in ("label", "why", "mixed", "source")]
            if "source" in text and isinstance(owner, (Request, Invariant, Premise, Assertion, Law)):
                owner.citation = text["source"]
            elif "source" in text:
                unused.append("source")
            if label and isinstance(owner, LABELED):
                owner.label = label
            elif label:
                unused.append("a label")
            if why:
                owner.why = why
            if "mixed" in text and isinstance(owner, Derivation):
                owner.mixed_label = text["mixed"]
            elif "mixed" in text:
                unused.append("mixed")
            if unused:
                raise PdlSyntaxError(entry.line, f"text gives {key[0]} {', '.join(unused)}, which it does not take")
            return
        member = key[1]
        owner = next((candidate for candidate in candidates if self.holds(candidate, member)), candidates[0])
        if isinstance(owner, EnumDefinition) and member in owner.values:
            self.refuse_unused(entry, {"label", "stored"})
            if label:
                owner.value_labels[member] = label
            if "stored" in text:
                owner.stored[member] = text["stored"]
        elif isinstance(owner, EntityDefinition) and member in dict(owner.fields):
            self.refuse_unused(entry, {"label", "why"})
            if label:
                owner.field_labels[member] = label
            if why:
                owner.field_notes[member] = why
        elif isinstance(owner, Machine) and member in owner.states:
            self.refuse_unused(entry, {"label", "stored"})
            owner.state_labels[member] = label
            if "stored" in text:
                owner.state_stored[member] = text["stored"]
        elif isinstance(owner, Machine) and member in owner.events:
            self.refuse_unused(entry, {"label", "why", "source"})
            owner.event_labels[member] = label
            if why:
                owner.event_notes[member] = why
            if "source" in text:
                owner.event_citations[member] = text["source"]
        elif isinstance(owner, Machine) and member in owner.counters:
            self.refuse_unused(entry, {"label"})
            owner.counter_labels[member] = label
        elif isinstance(owner, Machine) and member == "else" and owner.name in self.defaults:
            self.refuse_unused(entry, {"why", "source"})
            for handling in self.default_handlings.get(owner.name, []):
                handling.why = why
                handling.citation = text.get("source", "")
        else:
            raise PdlSyntaxError(entry.line, f"text names {'.'.join(key)}, which is not defined")


def import_statements(tokens: list[Token]) -> list[tuple[int, str]]:
    return [
        (token.line, following.value)
        for token, following in zip(tokens, tokens[1:])
        if token.kind == "word" and token.value == "import" and following.kind == "string"
    ]


class ImportedFiles(NamedTuple):
    tokens: dict[Path, list[Token]]
    edges: dict[Path | None, list[Path]]
    sources: list[tuple[int, Path]]

    def shorthands(self, source: Path | None) -> dict[str, Shorthand]:
        """Returns the definitions of every file that the source imports, directly or through another import."""
        found: dict[str, Shorthand] = {}
        seen: set[Path] = set()
        pending = list(self.edges.get(source, []))
        while pending:
            target = pending.pop(0)
            if target in seen or target == source:
                continue
            seen.add(target)
            for name, shorthand in local_shorthands(self.tokens[target]).items():
                found.setdefault(name, shorthand)
            pending += self.edges.get(target, [])
        return found


def load_imports(tokens: list[Token], source: Path | None, stack: list[Path | None], files: ImportedFiles) -> None:
    for line, relative in import_statements(tokens):
        if source is None:
            raise PdlSyntaxError(line, "an import needs the path of the importing file")
        target = (source.parent / relative).resolve()
        if target in stack:
            raise PdlSyntaxError(line, f"import cycle through {relative}")
        files.edges.setdefault(source.resolve(), []).append(target)
        if target in files.tokens:
            continue
        if not target.is_file():
            raise PdlSyntaxError(line, f"imported file {relative} does not exist")
        # Each imported file numbers its lines from its own offset, which no file reaches with its own lines.
        offset = 1_000_000 * (len(files.sources) + 1)
        files.sources.append((offset, target))
        try:
            text = target.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as error:
            raise PdlSyntaxError(line, f"imported file {relative} cannot be read: {error}") from None
        files.tokens[target] = tokenize(text, offset)
        load_imports(files.tokens[target], target, [*stack, target], files)


def imported_closure(target: Path, files: ImportedFiles, closures: dict[Path, Module]) -> Module:
    """Returns the module of an imported file with everything that it imports, parsing each file once per build."""
    if target in closures:
        return closures[target]
    parser = Parser(files.tokens[target], files.shorthands(target))
    imported = parser.module()
    imported.sources = files.sources
    if imported.imports:
        merge_imports(imported, target, files, closures)
        parser.refuse_foreign(imported)
        parser.place_texts(imported)
        parser.place_runs(imported)
    closures[target] = imported
    return imported


def merge_imports(module: Module, source: Path, files: ImportedFiles, closures: dict[Path, Module]) -> None:
    # A file that two imports reach shares its definitions with both, so each definition joins the module once.
    joined: set[int] = set()

    def fresh(items: list) -> list:
        kept = [item for item in items if id(item) not in joined]
        joined.update(id(item) for item in kept)
        return kept

    for _, relative in module.imports:
        target = (source.parent / relative).resolve()
        imported = imported_closure(target, files, closures)
        module.closures[target] = imported
        module.closures.update(imported.closures)
        module.enums += fresh(imported.enums)
        module.entities += fresh(imported.entities)
        module.terms += fresh(imported.terms)
        module.declarations += fresh(imported.declarations)
        module.unknowns += fresh(imported.unknowns)
        module.machines += fresh(imported.machines)
        module.requests += fresh(imported.requests)
        module.reactions += fresh(imported.reactions)
        module.constants += fresh(imported.constants)
        module.premises += fresh(imported.premises)
        module.bindings += fresh(imported.bindings)
        module.derivations += fresh(imported.derivations)
        module.rules += fresh(imported.rules)
        for name, count in imported.scopes.items():
            if name not in module.scopes:
                module.scopes[name] = count
                module.scope_lines[name] = imported.scope_lines[name]
        known = set(module.definitions)
        module.definitions += [item for item in imported.definitions if item[0] in IMPORTED_KINDS and item not in known]
    join_slices(module)


def slice_conflict(first: EntityDefinition, other: EntityDefinition) -> str:
    """Describes why two slices of one entity cannot form one entity, or returns an empty string when they can."""

    def mark(entity: EntityDefinition, name: str) -> str:
        if name in entity.fixed:
            return "fixed"
        return f"var init {entity.starts[name]}" if name in entity.starts else "neither fixed nor var"

    parts = []
    if first.key and other.key and first.key != other.key:
        parts.append(f"key {', '.join(first.key)} against {', '.join(other.key)}")
    types = dict(first.fields)
    for name, type_name in other.fields:
        if name not in types:
            continue
        if types[name] != type_name:
            parts.append(f"field {name} is {types[name]} against {type_name}")
        elif mark(first, name) != mark(other, name):
            parts.append(f"field {name} is {mark(first, name)} against {mark(other, name)}")
    return "; ".join(parts)


def join_slices(module: Module) -> None:
    """Joins the slices of one entity that different files declare into one entity, when their keys and shared fields agree."""
    wholes: dict[str, EntityDefinition] = {}
    copied: set[str] = set()
    entities: list[EntityDefinition] = []
    joined: set[int] = set()
    for entity in module.entities:
        whole = wholes.get(entity.name)
        if whole is None:
            wholes[entity.name] = entity
            entities.append(entity)
            continue
        # One file that declares an entity twice holds a duplicate, which the check reports.
        # An entity that another import already joined keeps the line of its first slice, so it arrives on the line of a declaration that is not its duplicate.
        conflict = slice_conflict(whole, entity)
        twice = whole.line != entity.line and module.locate(whole.line)[0] == module.locate(entity.line)[0]
        if conflict or twice:
            if conflict:
                module.slice_conflicts[entity.line] = conflict
            entities.append(entity)
            continue
        if entity.name not in copied:
            # The imported files share their entities with other imports, so the joined entity is a copy.
            copied.add(entity.name)
            position = entities.index(whole)
            whole = replace(
                whole,
                key=list(whole.key),
                fields=list(whole.fields),
                fixed=list(whole.fixed),
                starts=dict(whole.starts),
                field_labels=dict(whole.field_labels),
                field_notes=dict(whole.field_notes),
            )
            wholes[entity.name] = entities[position] = whole
        whole.key = whole.key or list(entity.key)
        names = dict(whole.fields)
        whole.fields += [item for item in entity.fields if item[0] not in names]
        whole.fixed += [name for name in entity.fixed if name not in names]
        whole.starts = {**entity.starts, **whole.starts}
        whole.field_labels = {**entity.field_labels, **whole.field_labels}
        whole.field_notes = {**entity.field_notes, **whole.field_notes}
        whole.label = whole.label or entity.label
        whole.why = whole.why or entity.why
        if entity.line != whole.line:
            joined.add(entity.line)
    module.entities = entities
    module.definitions = [item for item in module.definitions if item[0] != "entity" or item[2] not in joined]


def parse_module(text: str, source: Path | None = None) -> Module:
    tokens = tokenize(text)
    resolved = source.resolve() if source is not None else None
    files = ImportedFiles({}, {}, [])
    located = Module(name="", sources=files.sources)
    try:
        load_imports(tokens, source, [resolved], files)
    except PdlSyntaxError as error:
        path, line = located.locate(error.line)
        raise PdlSyntaxError(line, error.message, path or source) from None
    parser = Parser(tokens, files.shorthands(resolved))
    try:
        module = parser.module()
    except PdlSyntaxError as error:
        # A use of an imported definition reads the tokens of the file that declares it, so the error belongs to that file.
        path, line = located.locate(error.line)
        if path is None:
            raise
        raise PdlSyntaxError(line, error.message, path) from None
    module.sources = files.sources
    if module.imports:
        assert source is not None and resolved is not None
        try:
            merge_imports(module, source, files, {})
            parser.refuse_foreign(module)
            parser.place_texts(module)
            parser.place_runs(module)
        except PdlSyntaxError as error:
            path, line = module.locate(error.line)
            raise PdlSyntaxError(line, error.message, path or source) from None
    return module


def parse(text: str, source: Path | None = None) -> Module | Design:
    tokens = tokenize(text)
    if tokens and tokens[0].kind == "word" and tokens[0].value == "design":
        return Parser(tokens).design()
    return parse_module(text, source)
