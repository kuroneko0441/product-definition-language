"""Hole detection for product definition language modules."""

import operator
from collections import deque
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass, field, replace
from itertools import combinations, islice, product
from pathlib import Path
from typing import assert_never

from .compose import applied_names, attach_reactions, cause_of, same_file
from .ground import NONE, chosen_variable, expand, mentions, quantifiers, terms
from .kernel import Action, Assign, Increase, Update
from .solver import Block, TransitionSystem, Undecided, conflicting_laws, find_bound_world, find_world
from .project import Definition, beside, referenced_unknowns, statement_assumptions, union, unverified
from .syntax import PdlSyntaxError, parse, source_states
from .model import (
    TIME_ACTOR,
    And,
    Atom,
    Call,
    Can,
    Count,
    Derivation,
    Design,
    DesignScreen,
    EnumDefinition,
    Eventually,
    Exists,
    ForAll,
    Formula,
    Handling,
    Implies,
    InSet,
    Link,
    Machine,
    Module,
    Not,
    Or,
    Parameter,
    Premise,
    Reference,
    Request,
    Rule,
    Scenario,
    Term,
    Transition,
    is_number,
)

TIME_TYPES = ("Day", "Week", "Month")
BUILTIN_TYPES = ("Text", "Int", "Bool", "Timestamp", "Decimal", "Money", "Duration") + TIME_TYPES
ORDERINGS = {"<": operator.lt, "<=": operator.le, ">": operator.gt, ">=": operator.ge}
ENUMERATION_LIMIT = 20000
SAMPLE_LIMIT = 6
SYSTEM_LIMIT = 100000
# The first member of a node that stands for a step of a shadow, which no configuration part holds.
PASSING = "passing"
# Levels let a product definition with open questions still show that its defined part is consistent and covers every case.
LEVELS = ("poc", "logical", "usable", "confirmed")
DEFAULT_LEVEL = "usable"
KIND_LEVELS = {
    **dict.fromkeys(("SYNTAX", "UNDEFINED", "DUPLICATE", "CONTRADICTION", "UNIT_MISMATCH", "INCONSISTENT", "MISSING"), "poc"),
    **dict.fromkeys(
        (
            "UNCOVERED", "UNHANDLED", "OWNERLESS", "INAPPLICABLE", "UNREACHABLE", "TRAP", "OVERFLOW",
            "INVARIANT_VIOLATED", "ASSERTION_FAILED", "SCENARIO_FAILED", "TOO_LARGE",
        ),
        "logical",
    ),
    **dict.fromkeys(("UNKNOWN_STRUCTURE", "UNKNOWN_VALUE", "MISSING_SOURCE"), "usable"),
    "UNVERIFIED": "confirmed",
}
NOTE_KINDS = ("UNREFERENCED", "LABEL_DIFFERS", "REDECLARED", "DEPRECATED", "UNTRIGGERED", "RACE")


def kind_level(kind: str) -> str:
    if kind in NOTE_KINDS:
        return ""
    return KIND_LEVELS.get(kind, "poc")


def blocks(level: str, require: str) -> bool:
    return bool(level) and LEVELS.index(level) <= LEVELS.index(require)


def achieved(levels: list[str]) -> str:
    reached = ""
    for level in LEVELS:
        if any(blocks(found, level) for found in levels):
            break
        reached = level
    return reached


def base_type(type_name: str) -> str:
    return type_name.removesuffix("?")


@dataclass
class Step:
    event: str
    # The machine that owns the event, empty for an event without a machine.
    machine: str
    actors: list[str]
    # The values of the parameters of the event and of the free values that its guard reads.
    chosen: dict[str, str]


@dataclass
class Order:
    """One order of two events that a race lets happen together, with the values it ends with or None when it refuses the second."""

    steps: list[Step]
    outcome: dict[str, str] | None


@dataclass
class Witness:
    assignment: dict[str, str]
    path: list[str]
    # The events of the path with their actors and parameter values, empty when only the labels of the path are known.
    steps: list[Step] = field(default_factory=list)
    orders: list[Order] = field(default_factory=list)


@dataclass
class Finding:
    kind: str
    message: str
    line: int
    blocking: bool = True
    path: Path | None = None
    subject: tuple[str, ...] = ()
    witness: Witness | None = None
    key: str = ""
    level: str = ""


@dataclass
class Outcome:
    assignment: dict[str, str]
    rules: list[Rule]


@dataclass(frozen=True)
class Move:
    action: int
    successor: tuple
    chosen: tuple[tuple[str, str], ...]
    # The imported events that the move takes first, which change no value that the module reads.
    before: tuple["Move", ...] = ()


def unfold(moves: list[Move]) -> list[Move]:
    """Returns the moves with the imported events that each one takes first."""
    return [step for move in moves for step in (*move.before, move)]


@dataclass
class System:
    names: list[str]
    rigid: list[str]
    interesting: set[str]
    seen: dict[tuple, tuple | None]
    steps: dict[tuple, str]
    behind: dict[tuple, list[tuple]]
    actions: list[Action]
    ahead: dict[tuple, list[tuple[str, tuple]]] = field(default_factory=dict)
    fair: set[str] = field(default_factory=set)
    # Each move names the position of its action in actions and the parameter values that the move chose.
    moves: dict[tuple, list[Move]] = field(default_factory=dict)
    # The imported values that the module never reads, which differ between configurations that one configuration stands for.
    hidden: set[str] = field(default_factory=set)

    def assignment(self, config: tuple) -> dict[str, str]:
        return dict(zip(self.names, config))

    def labels(self, config: tuple) -> list[str]:
        return [self.actions[move.action].label for move in self.trail(config)[1]]

    def fixed(self, config: tuple) -> dict[str, str]:
        return dict(zip(self.rigid, config[len(config) - len(self.rigid) :]))

    def path(self, config: tuple) -> str:
        route = " -> ".join(self.labels(config)) or "the start"
        return f"{route} with {describe(self.fixed(config))}" if self.rigid else route

    def step(self, move: Move) -> Step:
        action = self.actions[move.action]
        return Step(action.origin.event, action.machine, list(action.origin.actors), dict(move.chosen))

    def trail(self, config: tuple) -> tuple[tuple, list[Move]]:
        """Returns the start and the moves of the shortest path to a configuration, which follow the moves that first reached each one."""
        path = []
        while (previous := self.seen[config]) is not None:
            label = self.steps[config]
            move = next(
                move
                for move in self.moves.get(previous, ())
                if move.successor == config and self.actions[move.action].label == label
            )
            path += reversed(unfold([move]))
            config = previous
        return config, list(reversed(path))

    def route(self, config: tuple) -> list[Step]:
        return [self.step(move) for move in self.trail(config)[1]]

    def witness(self, config: tuple, assignment: dict[str, str] | None = None) -> Witness:
        shown = self.fixed(config) if assignment is None else assignment
        return Witness(shown, self.labels(config), self.route(config))


class Index:
    def __init__(self, module: Module):
        self.enums = {}
        for definition in module.enums:
            self.enums.setdefault(definition.name, definition)
        for definition in module.variables:
            self.enums.setdefault(definition.name, definition)
        self.entities = {}
        for definition in module.entities:
            self.entities.setdefault(definition.name, definition)
        self.machines = {}
        for machine in module.machines:
            self.machines.setdefault(machine.name, machine)
            self.enums.setdefault(machine.name, EnumDefinition(machine.line, machine.name, list(machine.states)))
            for counter, maximum in machine.counters.items():
                values = [str(number) for number in range(maximum + 1)]
                self.enums.setdefault(counter, EnumDefinition(machine.line, counter, values))
        self.requests: dict[str, Request] = {}
        for request in module.requests:
            self.requests.setdefault(request.name, request)
        kinds = {"actor": set(), "external": set(), "action": set(), "permission": set()}
        for declaration in module.declarations:
            kinds[declaration.kind].add(declaration.name)
        self.internal_actors = kinds["actor"]
        self.actors = kinds["actor"] | kinds["external"]
        self.actions = kinds["action"]
        self.permissions = kinds["permission"]
        self.guarded_resources = {
            name for name, entity in self.entities.items() if not entity.passive
        }
        actions = [d for d in module.declarations if d.kind == "action"]
        self.action_lines = {d.name: d.line for d in actions}
        self.action_actors = {d.name: set(d.performed_by) for d in actions if d.performed_by}
        self.action_resources = {d.name: set(d.applies_to) for d in actions if d.applies_to}
        self.unknown_ids = {unknown.identifier for unknown in module.unknowns}
        self.starts = dict(module.mutable)
        obligations = [invariant.formula for invariant in module.invariants]
        premises = [premise.formula for premise in module.premises]
        self.obligation_terms = [(formula, free_enums(formula, self)) for formula in obligations]
        self.premise_terms = [(formula, free_enums(formula, self)) for formula in premises]
        self.invariant_terms = self.obligation_terms + self.premise_terms
        self.fact_line = min(
            (item.line for item in (*module.invariants, *module.premises)), default=0
        )
        self.system: System | None = None
        self.symbolic: TransitionSystem | None = None

    def applies(self, action: str, actor: str, resource: str) -> bool:
        return actor in self.action_actors.get(action, {actor}) and resource in self.action_resources.get(
            action, {resource}
        )


def describe(assignment: dict[str, str]) -> str:
    if not assignment:
        return "any condition"
    return ", ".join(f"{variable}={value}" for variable, value in sorted(assignment.items()))


def rule_matches(rule: Rule, actor: str, action: str, resource: str) -> bool:
    return all(
        pattern in ("*", value)
        for pattern, value in ((rule.actor, actor), (rule.action, action), (rule.resource, resource))
    )


def resolve(term: str, assignment: dict[str, str], bound: dict[str, str]) -> str:
    if term in bound:
        return bound[term]
    return assignment.get(term, term)


def evaluate(formula: Formula, assignment: dict[str, str], bound: dict[str, str], index: Index) -> bool:
    if isinstance(formula, Atom):
        left = resolve(formula.left, assignment, bound)
        right = resolve(formula.right, assignment, bound)
        if formula.operator in ORDERINGS:
            return is_number(left) and is_number(right) and ORDERINGS[formula.operator](int(left), int(right))
        return (left == right) == (formula.operator == "=")
    if isinstance(formula, InSet):
        return resolve(formula.left, assignment, bound) in formula.values
    if isinstance(formula, Not):
        return not evaluate(formula.operand, assignment, bound, index)
    if isinstance(formula, And):
        return all(evaluate(operand, assignment, bound, index) for operand in formula.operands)
    if isinstance(formula, Or):
        return any(evaluate(operand, assignment, bound, index) for operand in formula.operands)
    if isinstance(formula, Implies):
        return not evaluate(formula.premise, assignment, bound, index) or evaluate(
            formula.conclusion, assignment, bound, index
        )
    if isinstance(formula, ForAll):
        enum = index.enums.get(formula.enum)
        values = enum.values if enum is not None else []
        return all(evaluate(formula.body, assignment, {**bound, formula.variable: v}, index) for v in values)
    if isinstance(formula, (Exists, Count, Can, Eventually)):
        raise TypeError(f"{type(formula).__name__} has no value in a single state")
    assert_never(formula)


def free_enums(formula: Formula, index: Index, bound: frozenset[str] = frozenset()) -> set[str]:
    if isinstance(formula, Atom):
        terms = [formula.left, formula.right]
    elif isinstance(formula, InSet):
        terms = [formula.left]
    elif isinstance(formula, Not):
        return free_enums(formula.operand, index, bound)
    elif isinstance(formula, (And, Or)):
        return set().union(*(free_enums(operand, index, bound) for operand in formula.operands))
    elif isinstance(formula, Implies):
        return free_enums(formula.premise, index, bound) | free_enums(formula.conclusion, index, bound)
    elif isinstance(formula, ForAll):
        return free_enums(formula.body, index, bound | {formula.variable})
    elif isinstance(formula, (Exists, Count, Can, Eventually)):
        return set()
    else:
        assert_never(formula)
    return {term for term in terms if term in index.enums and term not in bound}


def guard_enums(conditions: list[Formula], index: Index) -> set[str]:
    return set().union(*(free_enums(condition, index) for condition in conditions))


def condition_holds(condition: Formula, assignment: dict[str, str], index: Index) -> bool:
    return free_enums(condition, index) <= assignment.keys() and evaluate(condition, assignment, {}, index)


def closure(index: Index, variables: set[str]) -> set[str]:
    chosen = set(variables)
    changed = True
    while changed:
        changed = False
        for _, enums in index.invariant_terms:
            if enums & chosen and not enums <= chosen:
                chosen |= enums
                changed = True
    return chosen


def solve(index: Index, variables: set[str], requirement: Formula) -> dict[str, str] | None:
    chosen = closure(index, variables)
    facts = [formula for formula, enums in index.invariant_terms if enums and enums <= chosen]
    values = {name: definition.values for name, definition in index.enums.items()}
    return find_world(values, [*facts, requirement], sorted(chosen))


def worlds(index: Index, variables: set[str]) -> list[dict[str, str]] | None:
    chosen = closure(index, variables)
    names = sorted(chosen)
    domains = [index.enums[name].values for name in names]
    size = 1
    for domain in domains:
        size *= len(domain)
    if size > ENUMERATION_LIMIT:
        return None
    result = []
    for values in product(*domains):
        assignment = dict(zip(names, values))
        if all(
            evaluate(formula, assignment, {}, index)
            for formula, enums in index.invariant_terms
            if enums and enums <= chosen
        ):
            result.append(assignment)
    return result


def open_worlds(index: Index, variables: set[str], fixed: set[str]) -> tuple[list[dict[str, str]] | None, list[Formula]]:
    """Returns the combinations of the values that a configuration leaves open, with the facts that also read the values it fixes."""
    chosen = closure(index, variables)
    names = sorted(chosen - fixed)
    domains = [index.enums[name].values for name in names]
    size = 1
    for domain in domains:
        size *= len(domain)
    joint = [formula for formula, enums in index.invariant_terms if enums and enums <= chosen and enums & fixed]
    if size > ENUMERATION_LIMIT:
        return None, joint
    own = [formula for formula, enums in index.invariant_terms if enums and enums <= chosen and not enums & fixed]
    result = []
    for values in product(*domains):
        assignment = dict(zip(names, values))
        if all(evaluate(formula, assignment, {}, index) for formula in own):
            result.append(assignment)
    return result, joint


def triple_outcomes(
    module: Module, index: Index, actor: str, action: str, resource: str
) -> list[Outcome] | None:
    matching = [rule for rule in module.rules if rule_matches(rule, actor, action, resource)]
    variables = set().union(*(guard_enums(rule.conditions, index) for rule in matching))
    assignments = worlds(index, variables)
    if assignments is None:
        return None
    return [
        Outcome(
            assignment,
            [rule for rule in matching if all(condition_holds(c, assignment, index) for c in rule.conditions)],
        )
        for assignment in assignments
    ]


def compile_text(
    text: str, source: Path | None = None, require: str = DEFAULT_LEVEL
) -> tuple[Module | Design | None, list[Finding]]:
    try:
        parsed = parse(text, source)
        if isinstance(parsed, Design) and source is None:
            raise PdlSyntaxError(1, "a design file needs its path, because its links name the modules beside it")
    except PdlSyntaxError as error:
        return None, [Finding("SYNTAX", error.message, error.line, path=error.path, key="SYNTAX:", level="poc")]
    if isinstance(parsed, Design) and source is not None:
        return parsed, check_design(parsed, beside(source), require)
    assert isinstance(parsed, Module)
    return parsed, check(parsed, require)


def settle(findings: list[Finding], require: str) -> list[Finding]:
    occurrences: dict[str, int] = {}
    for finding in findings:
        finding.level = kind_level(finding.kind)
        finding.blocking = blocks(finding.level, require)
        key = f"{finding.kind}:{'/'.join(finding.subject)}"
        occurrences[key] = occurrences.get(key, 0) + 1
        finding.key = key if occurrences[key] == 1 else f"{key}#{occurrences[key]}"
    return findings


LINK_PHRASES = {"opens": "that opens", "shows": "shown by", "triggers": "triggered by"}


def link_problem(link: Link, index: "Index", derived: set[str]) -> str:
    owner, _, member = link.path.partition(".")
    if link.kind == "opens":
        return "" if owner in index.actors | index.permissions else "is neither an actor nor a permission"
    if link.kind == "triggers" and not member:
        return "" if owner in index.requests else "is not an event without a machine"
    if link.kind == "triggers":
        machine = index.machines.get(owner)
        return "" if machine is not None and member in machine.events else "is not an event of a machine"
    if member:
        entity = index.entities.get(owner)
        return "" if entity is not None and member in dict(entity.fields) else "is not a field"
    return "" if owner in index.enums or owner in derived else "is not defined"


def check_links(screen: DesignScreen, index: "Index", derived: set[str]) -> list[Finding]:
    findings = []
    for link in screen.links:
        problem = link_problem(link, index, derived)
        if problem:
            message = f"{link.path} {LINK_PHRASES[link.kind]} screen {screen.name} {problem}"
            findings.append(Finding("UNDEFINED", message, link.line, subject=(screen.name, link.path)))
    return findings + check_assumptions(screen.assumes, index, screen.line, f"screen {screen.name}", (screen.name,))


def check_design(design: Design, definition: Definition, require: str = DEFAULT_LEVEL) -> list[Finding]:
    """Check a design file against the other files of its product definition, which the definition argument holds."""
    findings = []
    if design.name in {module.name for _, module in definition.modules} | {other.name for _, other in definition.designs}:
        message = f"design {design.name} shares its name with another file of the product definition"
        findings.append(Finding("DUPLICATE", message, 1, subject=(design.name,)))
    first: dict[str, int] = {}
    for screen in design.screens:
        if screen.name in first:
            message = f"screen {screen.name} is already defined on line {first[screen.name]}"
            findings.append(Finding("DUPLICATE", message, screen.line, subject=(screen.name,)))
        first.setdefault(screen.name, screen.line)
        listed: set[tuple[str, str]] = set()
        for link in screen.links:
            if (link.kind, link.path) in listed:
                message = f"screen {screen.name} lists {link.path} twice"
                findings.append(Finding("DUPLICATE", message, link.line, subject=(screen.name, link.path)))
            listed.add((link.kind, link.path))
    broken = [error.path.name for error in definition.errors if error.path] + [path.name for path, _ in definition.unreadable]
    if broken:
        message = f"the links are not checked, because {', '.join(broken)} beside this design cannot be read as a product definition file"
        findings.append(Finding("MISSING", message, 1, subject=(design.name,)))
    else:
        merged = union([module for _, module in definition.modules])
        index = Index(merged)
        derived = {derivation.name for derivation in merged.derivations}
        for screen in design.screens:
            findings.extend(check_links(screen, index, derived))
    return settle(findings, require)


def formula_names(formulas: list[Formula]) -> set[str]:
    names = {part for formula in formulas for term in terms(formula) for part in term.split(".")}
    return names | {found.enum for formula in formulas for found in quantifiers(formula)}


def clause_names(owner: Machine | Request) -> set[str]:
    conditions = [condition for item in (*owner.transitions, *owner.handlings) for condition in item.conditions]
    conditions += [change.condition for item in owner.transitions for change in item.changes if change.condition is not None]
    events = owner.parameters.values() if isinstance(owner, Machine) else [owner.parameters]
    return formula_names(conditions) - {parameter.name for parameters in events for parameter in parameters}


def machine_names(machine: Machine) -> set[str]:
    return clause_names(machine) | set(machine.counter_bounds.values())


def checks_triple(index: Index, actor: str, action: str, resource: str) -> bool:
    """Tells whether the coverage check reads the rules of a combination of actor, action, and entity."""
    return (
        actor in index.internal_actors
        and action in index.actions
        and resource in index.guarded_resources
        and index.applies(action, actor, resource)
    )


def checked_triples(index: Index) -> Iterator[tuple[str, str, str]]:
    for triple in product(sorted(index.internal_actors), sorted(index.actions), sorted(index.guarded_resources)):
        if checks_triple(index, *triple):
            yield triple


def settle_imported_rules(module: Module) -> tuple[set[tuple[str, str, str]], list[Rule]]:
    """Returns the combinations that an imported file checks with the same rules, and the rules of every other combination."""
    others = [(Index(imported), {id(rule) for rule in imported.rules}) for imported in module.closures.values()]
    settled: set[tuple[str, str, str]] = set()
    kept = {id(rule) for rule in module.rules if not module.imported(rule.line)}
    for triple in checked_triples(Index(module)) if others else ():
        matching = {id(rule) for rule in module.rules if rule_matches(rule, *triple)}
        if any(checks_triple(other, *triple) and matching <= rules for other, rules in others):
            settled.add(triple)
        else:
            kept |= matching
    return settled, [rule for rule in module.rules if id(rule) in kept]


def module_names(module: Module, machines: list[Machine], rules: list[Rule]) -> set[str]:
    formulas = [condition for rule in rules for condition in rule.conditions]
    formulas += [item.formula for item in (*module.invariants, *module.premises, *module.assertions) if not module.imported(item.line)]
    formulas += [condition for scenario in module.scenarios for condition in scenario.given]
    names = formula_names(formulas).union(*(machine_names(machine) for machine in machines))
    names = names.union(*(clause_names(request) for request in module.requests if not module.imported(request.line)))
    names |= {scenario.machine for scenario in module.scenarios} | {machine for _, machine, _, _ in module.fair}
    for scenario in module.joint_scenarios:
        names |= {*scenario.start, *scenario.expect, *(machine or event for machine, event in scenario.events)}
    # A computed value and a screen only name what they show, so the machines they name join no check of the states.
    return names


def changed_names(owner: Machine | Request) -> set[str]:
    """Returns the last name of every path that the clauses of a machine or an event without a machine set."""
    paths = [path for item in owner.transitions for path, _ in item.updates]
    paths += [change.path for item in owner.transitions for change in item.changes]
    return {path.rpartition(".")[2] for path in paths}


def without_unread_imports(module: Module) -> Module:
    """Returns the module with only the imported machines, events, and constants that bear on what it reads, and the assumptions of their files."""
    module = attach_reactions(module)
    own = [machine for machine in module.machines if not module.imported(machine.line)]
    taken = {machine.name for machine in own}
    candidates = []
    for machine in module.machines:
        if machine.name not in taken:
            taken.add(machine.name)
            candidates.append(machine)
    requests = [request for request in module.requests if module.imported(request.line)]
    settled, rules = settle_imported_rules(module)
    names = module_names(module, own, rules)
    # The imported event that a reaction of the module answers changes the machines of the module, so the checks include it.
    names |= {reaction.machine or reaction.event for reaction in module.reactions if not module.imported(reaction.line)}
    names = names.union(*(applied_names(owner) for owner in (*own, *module.requests) if not module.imported(owner.line)))
    kept: set[int] = set()
    included: set[str] = set()
    files: set[Path | None] = {None}
    while True:
        # A define of the module, whose cases the checks compare, or of a variable that the checks read makes them read its cases.
        bound = [
            binding
            for binding in module.bindings
            if not module.imported(binding.line) or binding.target.rpartition(".")[2] in names
        ]
        names = names.union(*(formula_names([formula for formula, _ in binding.cases]) for binding in bound))
        # A clause of an imported machine or event that changes an included machine or a field that the checks read changes what the module reads.
        read = included | names
        # An applied event happens only in the steps of the clauses that apply it, so the machines and events that apply it join with it.
        added = [
            machine
            for machine in candidates
            if id(machine) not in kept
            and (machine.name in names or names & machine.counters.keys() or (changed_names(machine) | applied_names(machine)) & read)
        ]
        reached = [
            request
            for request in requests
            if id(request) not in kept and (request.name in names or (changed_names(request) | applied_names(request)) & read)
        ]
        if not added and not reached:
            break
        kept |= {id(item) for item in (*added, *reached)}
        included |= {machine.name for machine in added}
        names = names.union(*(machine_names(machine) for machine in added), *(clause_names(request) for request in reached))
        names = names.union(*(applied_names(item) for item in (*added, *reached)), {request.name for request in reached})
        joined = {module.locate(machine.line)[0] for machine in added} - files
        files |= joined
        # An assumption of a file whose machine joins the checks reads names that join them too.
        names |= formula_names([premise.formula for premise in module.premises if module.locate(premise.line)[0] in joined])
    machines = [machine for machine in module.machines if not module.imported(machine.line) or id(machine) in kept]
    constants = [constant for constant in module.constants if not module.imported(constant.line) or constant.name in names]
    premises = [premise for premise in module.premises if module.locate(premise.line)[0] in files]
    requests = [request for request in module.requests if not module.imported(request.line) or id(request) in kept]
    entities = {machine.name: machine.entity for machine in module.machines}
    # An imported define of a variable that the checks never read belongs to its file, which checks it with the machines it reads.
    bindings = [binding for binding in module.bindings if not module.imported(binding.line) or binding.target.rpartition(".")[2] in names]
    return replace(
        module,
        machines=machines,
        requests=requests,
        constants=constants,
        premises=premises,
        bindings=bindings,
        machine_entities=entities,
        settled=settled,
    )


def premise_holes(module: Module, premises: list[Premise]) -> list[Finding]:
    alone = replace(module, invariants=[], premises=premises)
    return check_invariants(alone, Index(alone))


def listed(names: list[str]) -> str:
    return " and ".join(names) if len(names) < 3 else f"{', '.join(names[:-1])}, and {names[-1]}"


def sound_imported_premises(module: Module) -> tuple[Module, list[Finding]]:
    """Returns the module without the imported assumptions that cannot hold, and the finding of a clash between files."""
    files: dict[Path, list[Premise]] = {}
    for premise in module.premises:
        path = module.locate(premise.line)[0]
        if premise.name and path is not None:
            files.setdefault(path, []).append(premise)
    if not files:
        return module, []
    # The file that declares an assumption with a hole reports it, so the importing module checks without that file's assumptions.
    sound = {path: premises for path, premises in files.items() if not premise_holes(module, premises)}
    together = [premise for premises in sound.values() for premise in premises]
    findings = []
    if len(sound) > 1 and any(finding.kind == "CONTRADICTION" for finding in premise_holes(module, together)):
        names = [path.name for path in sound]
        message = f"the assumptions of {listed(names)} that the imported machines bring cannot hold together"
        findings.append(Finding("CONTRADICTION", message, module.imports[0][0], subject=tuple(names)))
        together = []
    kept = {id(premise) for premise in together}
    premises = [premise for premise in module.premises if not premise.name or not module.imported(premise.line) or id(premise) in kept]
    return replace(module, premises=premises), findings


def check(module: Module, require: str = DEFAULT_LEVEL) -> list[Finding]:
    module, problems = expand(without_unread_imports(module))
    module, findings = sound_imported_premises(module)
    index = Index(module)
    # A problem on an imported line concerns an imported machine, scope, or assumption, which the module that declares it reports.
    findings += [
        Finding(kind, message, line, subject=subject)
        for kind, message, line, subject in problems
        if not module.imported(line)
    ]
    # A finding on the line of an imported assumption is a hole of that assumption, except for a name that two files define.
    assumed = {premise.line for premise in module.premises if premise.name and module.imported(premise.line)}
    for step in (
        check_definitions,
        check_entities,
        check_bindings,
        check_invariants,
        check_views,
        check_actions,
        check_rules,
        check_permissions,
        check_machines,
        check_requests,
        check_compositions,
        check_system,
        check_fairness,
        check_assertions,
        check_enums,
        check_scenarios,
        check_joint_scenarios,
        check_laws,
        check_unknowns,
        check_races,
    ):
        found = step(module, index)
        findings.extend(found if step is check_definitions else [finding for finding in found if finding.line not in assumed])
    for finding in findings:
        finding.path, finding.line = module.locate(finding.line)
    return settle(findings, require)


@dataclass
class Analysis:
    module: Module
    index: Index
    # The enumerated configurations of every machine, or None when the module has no machine or its states pass the limit.
    system: System | None

    @property
    def limited(self) -> bool:
        return self.index.symbolic is not None


def analyze(module: Module) -> Analysis:
    """Enumerates the configurations of the machines of a module also when no check of it needs them."""
    expanded, _ = expand(without_unread_imports(module))
    expanded, _ = sound_imported_premises(expanded)
    index = Index(expanded)
    check_system(expanded, index, force=True)
    return Analysis(expanded, index, index.system)


def check_definitions(module: Module, index: Index) -> list[Finding]:
    first: dict[str, int] = {}
    findings = []

    def place(line: int) -> str:
        path, number = module.locate(line)
        return f"line {number}" if path is None else f"line {number} of {path.name}"

    for _, name, line in module.definitions:
        if name in first:
            message = f"{name} is defined twice ({place(first[name])} and {place(line)})"
            conflict = module.slice_conflicts.get(line) or module.slice_conflicts.get(first[name])
            if conflict:
                message += f", and the slices of the entity cannot be joined: {conflict}"
            # The finding stays in the module that checks it when one of the definitions is its own.
            own = first[name] if module.imported(line) and not module.imported(first[name]) else line
            findings.append(Finding("DUPLICATE", message, own, subject=(name,)))
        else:
            first[name] = line
    return findings


def check_bindings(module: Module, index: Index) -> list[Finding]:
    """Reports two cases of a define that name different values and can hold together."""
    findings = []
    reported: set[tuple[int, str, str]] = set()
    for binding in module.bindings:
        if module.imported(binding.line):
            continue
        for (first, value), (second, other) in combinations(binding.cases, 2):
            if value == other or (binding.line, value, other) in reported:
                continue
            both = And([first, second])
            world = solve(index, free_enums(both, index), both)
            if world is not None:
                reported.add((binding.line, value, other))
                message = f"define {binding.target} gives both {value} and {other} when {describe(world)}"
                findings.append(Finding("CONTRADICTION", message, binding.line, subject=("define", binding.target, value, other)))
    return findings


def check_entities(module: Module, index: Index) -> list[Finding]:
    findings = []
    known_types = set(BUILTIN_TYPES) | set(index.enums) | set(index.entities)
    for entity in module.entities:
        field_names = {name for name, _ in entity.fields}
        for key_field in entity.key:
            if key_field not in field_names:
                findings.append(
                    Finding(
                        "UNDEFINED",
                        f"key field {key_field} of entity {entity.name} is not one of its fields",
                        entity.line,
                        subject=(entity.name, key_field),
                    )
                )
        for field_name, type_name in entity.fields:
            if base_type(type_name).removeprefix("list ") not in known_types:
                findings.append(
                    Finding(
                        "UNDEFINED",
                        f"type {type_name} of {entity.name}.{field_name} is not defined",
                        entity.line,
                        subject=(entity.name, field_name),
                    )
                )
    return findings


def row_entities(module: Module, entity: str, source: str) -> list[str]:
    return [
        candidate.name
        for candidate in module.entities
        if any(base_type(type_name).removeprefix("list ") == entity for _, type_name in candidate.fields)
        and any(base_type(type_name).removeprefix("list ") == source for _, type_name in candidate.fields)
    ]


def term_enum(term: str, bound: dict[str, str], index: Index) -> str | None:
    if term in bound:
        return bound[term]
    return term if term in index.enums else None


def check_formula(
    formula: Formula,
    bound: dict[str, str],
    index: Index,
    line: int,
    findings: list[Finding],
    owner: tuple[str, ...],
) -> None:
    if isinstance(formula, Atom):
        left = term_enum(formula.left, bound, index)
        right = term_enum(formula.right, bound, index)
        numbers = [
            is_number(term) if enum is None else all(is_number(value) for value in index.enums[enum].values)
            for term, enum in ((formula.left, left), (formula.right, right))
        ]
        pair = (*owner, formula.left, formula.right)
        if formula.operator in ORDERINGS and not all(numbers):
            findings.append(
                Finding(
                    "UNIT_MISMATCH",
                    f"{formula.left} {formula.operator} {formula.right} compares values that are not numbers",
                    line,
                    subject=pair,
                )
            )
        elif all(numbers) and (left is not None or right is not None):
            return
        elif left is None and right is None:
            findings.append(
                Finding(
                    "UNDEFINED", f"neither {formula.left} nor {formula.right} is an enum or a bound variable", line, subject=pair
                )
            )
        elif left is not None and right is not None and left != right:
            findings.append(
                Finding("UNIT_MISMATCH", f"{formula.left} and {formula.right} are values of different enums", line, subject=pair)
            )
        elif left is None and formula.left not in index.enums[right].values:
            findings.append(Finding("UNDEFINED", f"{formula.left} is not a value of {right}", line, subject=pair))
        elif right is None and formula.right not in index.enums[left].values:
            findings.append(Finding("UNDEFINED", f"{formula.right} is not a value of {left}", line, subject=pair))
    elif isinstance(formula, InSet):
        enum = term_enum(formula.left, bound, index)
        if enum is None:
            findings.append(
                Finding("UNDEFINED", f"{formula.left} is not an enum or a bound variable", line, subject=(*owner, formula.left))
            )
        else:
            for value in formula.values:
                if value not in index.enums[enum].values:
                    findings.append(
                        Finding("UNDEFINED", f"{value} is not a value of {enum}", line, subject=(*owner, formula.left, value))
                    )
    elif isinstance(formula, (Not, Can, Eventually)):
        check_formula(formula.operand, bound, index, line, findings, owner)
    elif isinstance(formula, (And, Or)):
        for operand in formula.operands:
            check_formula(operand, bound, index, line, findings, owner)
    elif isinstance(formula, Implies):
        check_formula(formula.premise, bound, index, line, findings, owner)
        check_formula(formula.conclusion, bound, index, line, findings, owner)
    elif isinstance(formula, (ForAll, Exists, Count)):
        if formula.enum not in index.enums:
            findings.append(
                Finding("UNDEFINED", f"enum {formula.enum} of the quantifier is not defined", line, subject=(*owner, formula.enum))
            )
            return
        check_formula(formula.body, {**bound, formula.variable: formula.enum}, index, line, findings, owner)
    else:
        assert_never(formula)


def check_invariants(module: Module, index: Index) -> list[Finding]:
    findings: list[Finding] = []
    for item in (*module.invariants, *module.premises, *module.assertions):
        check_formula(item.formula, {}, index, item.line, findings, (item.name,))
    if findings:
        return findings
    for item, (formula, names) in zip((*module.invariants, *module.premises), index.invariant_terms):
        if not names and not evaluate(formula, {}, {}, index):
            findings.append(Finding("CONTRADICTION", f"{item.name} holds in no case", item.line, subject=(item.name,)))
    if findings:
        return findings
    enums = sorted(set().union(*(names for _, names in index.invariant_terms)))
    if not enums:
        return findings
    domains = [index.enums[name].values for name in enums]
    size = 1
    for domain in domains:
        size *= len(domain)
    if size > ENUMERATION_LIMIT:
        try:
            if solve(index, set(enums), And([])) is not None:
                return findings
        except Undecided:
            return [
                Finding(
                    "TOO_LARGE",
                    "the solver could not decide whether the invariants and assumptions admit a combination of values",
                    index.fact_line,
                    subject=(),
                )
            ]
    for values in product(*domains) if size <= ENUMERATION_LIMIT else ():
        assignment = dict(zip(enums, values))
        if all(evaluate(formula, assignment, {}, index) for formula, _ in index.invariant_terms):
            return findings
    return [
        Finding("CONTRADICTION", "the invariants and assumptions admit no combination of values", index.fact_line, subject=())
    ]


def linked(index: Index, first: str, second: str) -> bool:
    def refers(owner: str, target: str) -> bool:
        entity = index.entities.get(owner)
        return entity is not None and any(base_type(kind).removeprefix("list ") == target for _, kind in entity.fields)

    return first == second or refers(first, second) or refers(second, first)


def check_computed(
    derivation: Derivation, computed: dict[str, Derivation], machines: dict[str, str], variables: set[str], index: Index
) -> list[Finding]:
    findings = []
    name = derivation.name
    if base_type(derivation.type) not in (*BUILTIN_TYPES, *index.enums, *index.entities):
        findings.append(
            Finding("UNDEFINED", f"type {derivation.type} of {name} is not defined", derivation.line, subject=(name, derivation.type))
        )
    reached = set()
    pending = list(derivation.sources)
    while pending:
        source = pending.pop()
        if source in computed and source not in reached:
            reached.add(source)
            pending += computed[source].sources
    if name in reached:
        findings.append(Finding("UNDEFINED", f"{name} is computed from itself", derivation.line, subject=(name,)))
    for source in derivation.sources:
        owner, _, attribute = source.partition(".")
        if source in computed:
            owner = computed[source].entity
        elif source in machines:
            owner = machines[source]
            if not owner:
                continue
        elif source in variables:
            continue
        elif owner not in index.entities:
            findings.append(
                Finding(
                    "UNDEFINED",
                    f"source {source} of {name} is not an entity, a field, a computed value, a machine, or an enum",
                    derivation.line,
                    subject=(name, source),
                )
            )
            continue
        elif attribute and attribute not in dict(index.entities[owner].fields):
            findings.append(Finding("UNDEFINED", f"source {source} of {name} is not a field", derivation.line, subject=(name, source)))
            continue
        if derivation.entity in index.entities and not linked(index, derivation.entity, owner):
            findings.append(
                Finding(
                    "UNDEFINED",
                    f"source {source} of {name} is not linked to {derivation.entity} by a field",
                    derivation.line,
                    subject=(name, source),
                )
            )
    return findings


def check_views(module: Module, index: Index) -> list[Finding]:
    findings = []
    derived = {derivation.name for derivation in module.derivations}
    computed = {derivation.name: derivation for derivation in module.derivations if derivation.type}
    # Expansion renames each copy of a machine of an entity to <instance>.<machine>, and a source names the machine.
    machines = {machine.name.rpartition(".")[2]: machine.entity for machine in index.machines.values()}
    machines = {**module.machine_entities, **machines}
    # An enum is also one variable of the product definition, so like a machine of no entity it needs no link.
    variables = {enum.name for enum in module.enums}
    # The file that declares a computed value reports its holes, and the importing module only reads it as a source.
    for derivation in (derivation for derivation in module.derivations if not module.imported(derivation.line)):
        enum = index.enums.get(derivation.source)
        if derivation.entity not in index.entities:
            findings.append(
                Finding(
                    "UNDEFINED",
                    f"entity {derivation.entity} of {derivation.name} is not defined",
                    derivation.line,
                    subject=(derivation.name, derivation.entity),
                )
            )
        if derivation.type:
            findings.extend(check_computed(derivation, computed, machines, variables, index))
            continue
        if enum is None:
            findings.append(
                Finding(
                    "UNDEFINED",
                    f"enum {derivation.source} of {derivation.name} is not defined",
                    derivation.line,
                    subject=(derivation.name, derivation.source),
                )
            )
            continue
        if derivation.mixed in enum.values:
            findings.append(
                Finding(
                    "DUPLICATE",
                    f"mixed value {derivation.mixed} is already a value of {derivation.source}",
                    derivation.line,
                    subject=(derivation.name, derivation.mixed),
                )
            )
        if derivation.entity in index.entities and not row_entities(module, derivation.entity, derivation.source):
            findings.append(
                Finding(
                    "UNDEFINED",
                    f"no entity links {derivation.entity} to {derivation.source}, so {derivation.name} has no rows to derive from",
                    derivation.line,
                    subject=(derivation.name,),
                )
            )
    for screen in module.screens:
        message = f"screen {screen.name} is written in a module, which a later release refuses, so move it to a design file"
        findings.append(Finding("DEPRECATED", message, screen.line, blocking=False, subject=(screen.name,)))
        if screen.entity not in index.entities:
            findings.append(
                Finding(
                    "UNDEFINED",
                    f"entity {screen.entity} of screen {screen.name} is not defined",
                    screen.line,
                    subject=(screen.name, screen.entity),
                )
            )
        for item in screen.shows:
            if "." in item:
                entity_name, attribute = item.split(".", 1)
                entity = index.entities.get(entity_name)
                if entity is None or attribute not in dict(entity.fields):
                    findings.append(
                        Finding("UNDEFINED", f"{item} shown by screen {screen.name} is not a field", screen.line, subject=(screen.name, item))
                    )
            elif item not in index.enums and item not in derived:
                findings.append(
                    Finding("UNDEFINED", f"{item} shown by screen {screen.name} is not defined", screen.line, subject=(screen.name, item))
                )
        for actor in screen.actors:
            if actor not in index.actors | index.permissions:
                message = f"{actor} of screen {screen.name} is neither an actor nor a permission"
                findings.append(Finding("UNDEFINED", message, screen.line, subject=(screen.name, actor)))
    return findings


def check_condition(condition: Formula, index: Index, line: int, owner: tuple[str, ...]) -> list[Finding]:
    findings: list[Finding] = []
    check_formula(condition, {}, index, line, findings, owner)
    return findings


def check_assumptions(
    assumes: list[str], index: Index, line: int, owner: str, subject: tuple[str, ...]
) -> list[Finding]:
    return [
        Finding("UNDEFINED", f"assumption {name} of {owner} is not declared as unknown", line, subject=(*subject, name))
        for name in assumes
        if name not in index.unknown_ids
    ]


def check_actions(module: Module, index: Index) -> list[Finding]:
    findings = []
    for declaration in module.declarations:
        for kind, names, known in (
            ("actor", declaration.performed_by, index.actors),
            ("entity", declaration.applies_to, set(index.entities)),
            ("permission", declaration.grants, index.permissions),
        ):
            for name in names:
                if name not in known:
                    findings.append(
                        Finding(
                            "UNDEFINED",
                            f"{kind} {name} of {declaration.kind} {declaration.name} is not defined",
                            declaration.line,
                            subject=(declaration.name, name),
                        )
                    )
    return findings


def check_rules(module: Module, index: Index) -> list[Finding]:
    findings = []
    for rule in (rule for rule in module.rules if not module.imported(rule.line)):
        triple = (rule.actor, rule.action, rule.resource)
        for kind, value, allowed in (
            ("actor", rule.actor, index.action_actors.get(rule.action)),
            ("resource", rule.resource, index.action_resources.get(rule.action)),
        ):
            if allowed is not None and value != "*" and value not in allowed:
                findings.append(
                    Finding(
                        "INAPPLICABLE", f"action {rule.action} does not apply to {kind} {value}", rule.line, subject=(*triple, value)
                    )
                )
        references = (
            ("actor", rule.actor, index.actors),
            ("action", rule.action, index.actions),
            ("resource", rule.resource, set(index.entities)),
        )
        for kind, value, known in references:
            if value != "*" and value not in known:
                findings.append(Finding("UNDEFINED", f"{kind} {value} is not defined", rule.line, subject=(*triple, value)))
        for condition in rule.conditions:
            findings.extend(check_condition(condition, index, rule.line, triple))
        findings.extend(check_assumptions(rule.assumes, index, rule.line, "a rule", triple))
        if rule.requires and rule.requires not in index.entities and rule.requires not in index.enums:
            findings.append(
                Finding("UNDEFINED", f"required item {rule.requires} is not defined", rule.line, subject=(*triple, rule.requires))
            )
    return findings


def check_permissions(module: Module, index: Index) -> list[Finding]:
    findings = []
    for actor, action, resource in checked_triples(index):
        # The imported file that checks the same rules of a combination reports its holes.
        if (actor, action, resource) in module.settled:
            continue
        outcomes = triple_outcomes(module, index, actor, action, resource)
        label = f"{actor} {action} {resource}"
        triple = (actor, action, resource)
        matching = [rule for rule in module.rules if rule_matches(rule, actor, action, resource)]
        line = matching[0].line if matching else index.action_lines[action]
        if outcomes is None:
            variables = set().union(*(guard_enums(rule.conditions, index) for rule in matching))
            applies = {effect: Or([And(rule.conditions) for rule in matching if rule.effect == effect]) for effect in ("permit", "forbid")}
            try:
                clash = solve(index, variables, And(list(applies.values())))
                gap = solve(index, variables, Not(Or(list(applies.values()))))
            except Undecided:
                findings.append(Finding("TOO_LARGE", f"the solver could not decide the rules for {label}", line, subject=triple))
                continue
            if clash is not None:
                lines = sorted(
                    rule.line for rule in matching if all(condition_holds(c, clash, index) for c in rule.conditions)
                )
                findings.append(
                    Finding(
                        "CONTRADICTION",
                        f"{label} is both permitted and forbidden when {describe(clash)}"
                        f" (rules at lines {', '.join(map(str, lines))})",
                        lines[0],
                        subject=triple,
                        witness=Witness(clash, []),
                    )
                )
            if gap is not None:
                findings.append(
                    Finding("UNCOVERED", f"{label} has no rule when {describe(gap)}", line, subject=triple, witness=Witness(gap, []))
                )
            continue
        contradictions = [
            outcome
            for outcome in outcomes
            if {rule.effect for rule in outcome.rules} == {"permit", "forbid"}
        ]
        uncovered = [outcome for outcome in outcomes if not outcome.rules]
        if contradictions:
            sample = contradictions[0]
            lines = sorted({rule.line for rule in sample.rules})
            findings.append(
                Finding(
                    "CONTRADICTION",
                    f"{label} is both permitted and forbidden when {describe(sample.assignment)}"
                    f" (rules at lines {', '.join(map(str, lines))}; {len(contradictions)} combinations)",
                    lines[0],
                    subject=triple,
                    witness=Witness(sample.assignment, []),
                )
            )
        if uncovered:
            listed = "; ".join(describe(outcome.assignment) for outcome in uncovered[:SAMPLE_LIMIT])
            more = f"; and {len(uncovered) - SAMPLE_LIMIT} more" if len(uncovered) > SAMPLE_LIMIT else ""
            findings.append(
                Finding(
                    "UNCOVERED",
                    f"{label} has no rule when {listed}{more} ({len(uncovered)} combinations)",
                    line,
                    subject=triple,
                    witness=Witness(uncovered[0].assignment, []),
                )
            )
    return findings


def reachable_from(start: str, edges: dict[str, set[str]]) -> set[str]:
    seen = {start}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        for neighbor in edges.get(current, ()):
            if neighbor not in seen:
                seen.add(neighbor)
                queue.append(neighbor)
    return seen


def transition_outcome(transition: Transition) -> tuple:
    changes: dict[str, list[tuple[str, int]]] = {}
    for counter, operator, amount in transition.effects:
        changes.setdefault(counter, []).append((operator, amount))
    counters = tuple(sorted((counter, tuple(steps)) for counter, steps in changes.items()))
    return transition.target, counters, tuple(sorted(dict(transition.updates).items()))


def flattened(formula: Formula) -> list[Formula]:
    return [part for operand in formula.operands for part in flattened(operand)] if isinstance(formula, And) else [formula]


def entering(machines: list[Machine], requests: list[Request] | None = None) -> dict[str, set[tuple[str, str]]]:
    """Returns for each machine the edges that changes in clauses of other machines and of events without a machine add to its states."""
    known = {machine.name: machine for machine in machines}
    edges: dict[str, set[tuple[str, str]]] = {}
    clauses = [(machine.name, transition) for machine in machines for transition in machine.transitions]
    clauses += [("", transition) for request in requests or [] for transition in request.transitions]
    for owner, transition in clauses:
        for name, value in transition.updates:
            other = known.get(name)
            if other is None or name == owner:
                continue
            sources = list(other.states)
            for part in (part for condition in transition.conditions for part in flattened(condition)):
                chosen = source_states(part, other)
                if chosen is not None:
                    sources = [state for state in sources if state in chosen]
            edges.setdefault(name, set()).update((state, value) for state in sources)
    return edges


def possible(machine: Machine, transition: Transition, index: Index) -> bool:
    conditions = [*([Atom(machine.name, "=", transition.source)] if transition.source else []), *transition.conditions]
    variables = guard_enums(conditions, index)
    assignments = worlds(index, variables)
    if assignments is not None:
        return any(all(condition_holds(condition, assignment, index) for condition in conditions) for assignment in assignments)
    try:
        return solve(index, variables, And(conditions)) is not None
    except Undecided:
        return True


def check_changes(machine: Machine, index: Index, reported: set[int]) -> list[Finding]:
    findings = []
    for transition in machine.transitions:
        if transition.line in reported:
            continue
        values: dict[str, list[str]] = {}
        for name, value in transition.updates:
            found = values.setdefault(name, [])
            if value not in found:
                found.append(value)
        if machine.name in values and transition.target not in values[machine.name]:
            values[machine.name].insert(0, transition.target)
        clashes = [(name, found) for name, found in values.items() if len(found) > 1]
        if not clashes or not possible(machine, transition, index):
            continue
        reported.add(transition.line)
        name, found = clashes[0]
        findings.append(
            Finding(
                "CONTRADICTION",
                f"the changes of the clause set {name} to {listed(found)} in one step",
                transition.line,
                subject=(machine.name, transition.event, name) if transition.source else (transition.event, name),
            )
        )
    return findings


def agrees(world: dict[str, str], assignment: dict[str, str]) -> bool:
    return all(assignment.get(variable, value) == value for variable, value in world.items())


def check_guards(
    machine: Machine,
    grouped: dict[tuple[str, str], list[Transition]],
    else_covered: set[tuple[str, str]],
    index: Index,
    guarded_handlings: dict[tuple[str, str], list[Handling]] | None = None,
) -> list[Finding]:
    findings = []
    guarded_handlings = guarded_handlings or {}
    for (state, event) in [*grouped, *(key for key in guarded_handlings if key not in grouped)]:
        group = grouped.get((state, event), [])
        held = guarded_handlings.get((state, event), [])
        if len(group) == 1 and not group[0].conditions and not held:
            continue
        label = f"{state} on {event}" if state else event
        subject = (machine.name, state, event) if state else (event,)
        line = (group or held)[0].line
        if held and any(not transition.conditions for transition in group):
            findings.append(
                Finding(
                    "CONTRADICTION",
                    f"{label} is both an unconditional transition and a guarded {held[0].kind}",
                    line,
                    subject=subject,
                )
            )
            continue
        if len(group) > 1 and any(not transition.conditions for transition in group):
            destinations = {transition.target for transition in group}
            if len(destinations) > 1:
                findings.append(
                    Finding("CONTRADICTION", f"{label} leads to {', '.join(sorted(destinations))}", line, subject=subject)
                )
            elif len({transition_outcome(transition) for transition in group}) > 1:
                changed = "counters" if len({transition_outcome(transition)[1] for transition in group}) > 1 else "fields"
                written = {name for transition in group for name, _ in transition.updates}
                if changed == "fields" and written & index.machines.keys():
                    changed = "fields or other machines"
                findings.append(
                    Finding("CONTRADICTION", f"{label} changes the {changed} in different ways", line, subject=subject)
                )
            continue
        variables = set().union(*(guard_enums(item.conditions, index) for item in (*group, *held)))
        assignments = worlds(index, variables)
        if assignments is None:
            moves: list[Formula] = [And(transition.conditions) for transition in group]
            holds: list[Formula] = [And(handling.conditions) for handling in held]
            clashes: list[Formula] = [
                And([moves[first], moves[second]])
                for first in range(len(group))
                for second in range(first + 1, len(group))
                if transition_outcome(group[first]) != transition_outcome(group[second])
            ]
            try:
                clash = solve(index, variables, Or([*clashes, And([Or(moves), Or(holds)])]))
                gap = None if (state, event) in else_covered else solve(index, variables, Not(Or([*moves, *holds])))
            except Undecided:
                findings.append(
                    Finding("TOO_LARGE", f"the solver could not decide the outcomes of {label}", line, subject=subject)
                )
                continue
            if clash is not None:
                findings.append(
                    Finding(
                        "CONTRADICTION",
                        f"{label} has conflicting outcomes when {describe(clash)}",
                        line,
                        subject=subject,
                        witness=Witness(clash, []),
                    )
                )
            if gap is not None:
                findings.append(
                    Finding(
                        "UNCOVERED", f"{label} has no outcome when {describe(gap)}", line, subject=subject, witness=Witness(gap, [])
                    )
                )
            continue
        conflicts = []
        gaps = []
        for assignment in assignments:
            applicable = [t for t in group if all(condition_holds(c, assignment, index) for c in t.conditions)]
            applicable_held = [h for h in held if all(condition_holds(c, assignment, index) for c in h.conditions)]
            if len({transition_outcome(t) for t in applicable}) > 1 or (applicable and applicable_held):
                conflicts.append(assignment)
            elif not applicable and not applicable_held and (state, event) not in else_covered:
                gaps.append(assignment)
        if conflicts:
            findings.append(
                Finding(
                    "CONTRADICTION",
                    f"{label} has conflicting outcomes when {describe(conflicts[0])} ({len(conflicts)} combinations)",
                    line,
                    subject=subject,
                    witness=Witness(conflicts[0], []),
                )
            )
        if gaps:
            listed = "; ".join(describe(a) for a in gaps[:SAMPLE_LIMIT])
            findings.append(
                Finding(
                    "UNCOVERED",
                    f"{label} has no outcome when {listed} ({len(gaps)} combinations)",
                    line,
                    subject=subject,
                    witness=Witness(gaps[0], []),
                )
            )
    return findings


def check_owners(actors: list[str], label: str, line: int, owner: tuple[str, ...], index: Index) -> list[Finding]:
    findings = []
    if not actors:
        findings.append(Finding("OWNERLESS", f"{label} has no actor", line, subject=owner))
    for actor in actors:
        if actor not in index.actors | index.permissions | {TIME_ACTOR}:
            findings.append(
                Finding("UNDEFINED", f"{actor} in {label} is neither an actor nor a permission", line, subject=(*owner, actor))
            )
    return findings


def check_clause(transition: Transition, label: str, owner: tuple[str, ...], index: Index, unlimited: set[int]) -> list[Finding]:
    findings = check_assumptions(transition.assumes, index, transition.line, label, owner)
    findings += check_owners(transition.actors, label, transition.line, owner, index)
    # The transitions of one clause share its line, so the clause is reported once.
    if TIME_ACTOR in transition.actors and not transition.after and transition.line not in unlimited:
        unlimited.add(transition.line)
        message = f"{label} happens as time passes but gives no time limit, so tag the clause and give it after in the text block"
        findings.append(Finding("MISSING", message, transition.line, subject=owner))
    for condition in transition.conditions:
        findings.extend(check_condition(condition, index, transition.line, owner))
    return findings


def check_requests(module: Module, index: Index) -> list[Finding]:
    """Check each event without a machine as the event of a machine with one state that the event never leaves."""
    findings = []
    reported: set[int] = set()
    # The file that declares an imported event reports its findings, so the importing module only explores its changes.
    for request in (request for request in module.requests if not module.imported(request.line)):
        name = request.name
        unlimited: set[int] = set()
        for transition in request.transitions:
            # The copies that expansion splits one clause into repeat the findings of its first copy.
            if not transition.variant:
                findings.extend(check_clause(transition, name, (name,), index, unlimited))
        for handling in (handling for handling in request.handlings if not handling.variant):
            findings.extend(check_assumptions(handling.assumes, index, handling.line, name, (name,)))
            if handling.kind == "accept":
                findings.extend(check_owners(handling.actors, name, handling.line, (name,), index))
            for condition in handling.conditions:
                findings.extend(check_condition(condition, index, handling.line, (name,)))
        pair = ("", name)
        grouped: dict[tuple[str, str], list[Transition]] = {pair: request.transitions} if request.transitions else {}
        guarded = [handling for handling in request.handlings if handling.conditions]
        covered: set[tuple[str, str]] = {pair} if len(guarded) < len(request.handlings) else set()
        if not grouped and not guarded and not covered:
            findings.append(Finding("UNCOVERED", f"{name} has no outcome when {describe({})}", request.line, subject=(name,)))
        stand_in = Machine(request.line, name, transitions=request.transitions)
        findings.extend(check_guards(stand_in, grouped, covered, index, {pair: guarded} if guarded else {}))
        findings.extend(check_changes(stand_in, index, reported))
    return findings


def satisfying(conditions: list[Formula], index: Index) -> dict[str, str] | None:
    """Returns a combination of values that satisfies the conditions, or None when none does or the solver cannot decide."""
    variables = guard_enums(conditions, index)
    assignments = worlds(index, variables)
    if assignments is not None:
        return next((item for item in assignments if all(condition_holds(c, item, index) for c in conditions)), None)
    try:
        return solve(index, variables, And(conditions))
    except Undecided:
        return None


def check_reaction_causes(module: Module) -> list[Finding]:
    findings = []
    for reaction in (reaction for reaction in module.reactions if not module.imported(reaction.line)):
        subject = (reaction.title,)
        cause = cause_of(module, reaction)
        if cause is None:
            kind = "an event of an imported machine" if reaction.machine else "an imported event without a machine"
            findings.append(Finding("UNDEFINED", f"{reaction.title} that on names is not {kind}", reaction.line, subject=subject))
        elif same_file(module, cause.line, reaction.line):
            message = f"{reaction.title} belongs to the module, whose clauses set its machines with their own changes"
            findings.append(Finding("UNDEFINED", message, reaction.line, subject=subject))
    return findings


def check_compositions(module: Module, index: Index) -> list[Finding]:
    """Checks that the changes of reactions agree in each step and that a clause applies an imported event only where that event accepts."""
    findings = check_reaction_causes(module)
    for reaction in (reaction for reaction in module.reactions if not module.imported(reaction.line)):
        for clause in reaction.clauses:
            findings.extend(check_assumptions(clause.assumes, index, clause.line, f"the reaction to {reaction.title}", (reaction.title,)))
    reported: set[int] = set()
    owners: list[Machine] = [*module.machines, *(Machine(request.line, request.name, transitions=request.transitions) for request in module.requests)]
    for owner in owners:
        for transition in owner.transitions:
            lines = [line for line in transition.reacted if not module.imported(line)]
            if not lines or lines[0] in reported:
                continue
            clash = check_changes(replace(owner, transitions=[transition]), index, set())
            if clash:
                reported.add(lines[0])
                message = clash[0].message.replace("the changes of the clause", f"the changes that the reactions add to {transition.event}")
                findings.append(Finding("CONTRADICTION", message, lines[0], subject=clash[0].subject))
    for refusal in module.refusals:
        if module.imported(refusal.line) or refusal.line in reported:
            continue
        machine = next((machine for machine in module.machines if machine.name == refusal.machine), None)
        source = [Atom(refusal.machine, "=", refusal.transition.source)] if machine is not None and refusal.transition.source else []
        world = satisfying([*source, *refusal.transition.conditions], index)
        if world is None:
            continue
        reported.add(refusal.line)
        title = f"{refusal.machine.rpartition('.')[2]}.{refusal.event}" if refusal.machine else refusal.event
        message = f"the clause of {title} applies {refusal.applied}, which refuses when {describe(world)}"
        findings.append(Finding("CONTRADICTION", message, refusal.line, subject=(title, refusal.applied), witness=Witness(world, [])))
    return findings


def check_machine(machine: Machine, index: Index, entered: set[tuple[str, str]] | None = None) -> list[Finding]:
    entered = entered or set()
    findings = []
    states = set(machine.states)
    events = set(machine.events)
    name = machine.name
    if not machine.initial:
        findings.append(Finding("MISSING", f"machine {name} has no initial state", machine.line, subject=(name, "initial")))
    elif machine.initial not in states:
        findings.append(
            Finding("UNDEFINED", f"initial state {machine.initial} is not a state", machine.line, subject=(name, machine.initial))
        )
    if not machine.terminals and not machine.cyclic:
        findings.append(
            Finding("MISSING", f"machine {name} has no terminal state and is not cyclic", machine.line, subject=(name, "terminal"))
        )
    for terminal in machine.terminals:
        if terminal not in states:
            findings.append(
                Finding("UNDEFINED", f"terminal state {terminal} is not a state", machine.line, subject=(name, terminal))
            )
    forward: dict[str, set[str]] = {}
    backward: dict[str, set[str]] = {}
    targets: dict[tuple[str, str], set[str]] = {}
    grouped: dict[tuple[str, str], list[Transition]] = {}
    unlimited: set[int] = set()
    for transition in machine.transitions:
        noted = len(findings)
        label = f"{transition.source} -> {transition.target} on {transition.event}"
        owner = (name, transition.source, transition.event, transition.target)
        valid = True
        for state in (transition.source, transition.target):
            if state not in states:
                findings.append(
                    Finding("UNDEFINED", f"state {state} in {label} is not a state", transition.line, subject=(*owner, state))
                )
                valid = False
        if transition.event not in events:
            findings.append(
                Finding(
                    "UNDEFINED",
                    f"event {transition.event} in {label} is not an event",
                    transition.line,
                    subject=(*owner, transition.event),
                )
            )
            valid = False
        findings.extend(check_clause(transition, label, owner, index, unlimited))
        for counter, operator, amount in transition.effects:
            maximum = machine.counters.get(counter)
            if maximum is None:
                findings.append(
                    Finding(
                        "UNDEFINED",
                        f"counter {counter} in {label} is not a counter of {name}",
                        transition.line,
                        subject=(*owner, counter),
                    )
                )
            elif operator == "=" and not 0 <= amount <= maximum:
                findings.append(
                    Finding(
                        "UNDEFINED",
                        f"{counter} = {amount} in {label} is outside 0..{maximum}",
                        transition.line,
                        subject=(*owner, counter),
                    )
                )
            elif operator == "+" and amount <= 0:
                findings.append(
                    Finding(
                        "UNDEFINED",
                        f"{counter} + {amount} in {label} does not increase the counter",
                        transition.line,
                        subject=(*owner, counter),
                    )
                )
        # The copies that expansion splits one clause into repeat the findings of its first copy.
        if transition.variant:
            del findings[noted:]
        if valid:
            forward.setdefault(transition.source, set()).add(transition.target)
            backward.setdefault(transition.target, set()).add(transition.source)
            targets.setdefault((transition.source, transition.event), set()).add(transition.target)
            grouped.setdefault((transition.source, transition.event), []).append(transition)
    handled = set(targets)
    else_covered: set[tuple[str, str]] = set()
    guarded_handlings: dict[tuple[str, str], list[Handling]] = {}
    for handling in machine.handlings:
        owner = (name, handling.state, handling.event)
        noted = len(findings)
        for kind, value, known in (("state", handling.state, states), ("event", handling.event, events)):
            if value != "*" and value not in known:
                findings.append(
                    Finding("UNDEFINED", f"{kind} {value} in {handling.kind} is not defined", handling.line, subject=(*owner, value))
                )
        findings.extend(check_assumptions(handling.assumes, index, handling.line, handling.kind, owner))
        if handling.kind == "accept":
            findings.extend(check_owners(handling.actors, f"else accept on {handling.event}", handling.line, owner, index))
        for condition in handling.conditions:
            findings.extend(check_condition(condition, index, handling.line, owner))
        if handling.variant:
            del findings[noted:]
        pairs = (
            [(state, handling.event) for state in machine.states]
            if handling.state == "*"
            else [(handling.state, handling.event)]
        )
        for pair in pairs:
            group = grouped.get(pair)
            if handling.conditions:
                unguarded = group is not None and any(not transition.conditions for transition in group)
                if not (handling.state == "*" and unguarded):
                    guarded_handlings.setdefault(pair, []).append(handling)
            elif group is None:
                handled.add(pair)
                else_covered.add(pair)
            elif all(transition.conditions for transition in group):
                else_covered.add(pair)
            elif handling.state != "*":
                findings.append(
                    Finding(
                        "CONTRADICTION",
                        f"{pair[0]} on {pair[1]} is both a transition and {handling.kind}",
                        handling.line,
                        subject=(name, *pair),
                    )
                )
    findings.extend(check_guards(machine, grouped, else_covered, index, guarded_handlings))
    handled |= set(guarded_handlings)
    for source, target in entered:
        forward.setdefault(source, set()).add(target)
        backward.setdefault(target, set()).add(source)
    if machine.initial in states:
        reachable = reachable_from(machine.initial, forward)
        for state in machine.states:
            if state not in reachable:
                findings.append(
                    Finding("UNREACHABLE", f"state {state} of {name} cannot be reached", machine.line, subject=(name, state))
                )
    valid_terminals = [terminal for terminal in machine.terminals if terminal in states]
    if machine.cyclic and machine.initial in states:
        can_return = reachable_from(machine.initial, backward)
        for state in machine.states:
            if state not in can_return:
                findings.append(
                    Finding(
                        "TRAP", f"state {state} of {name} cannot return to the initial state", machine.line, subject=(name, state)
                    )
                )
    elif valid_terminals:
        can_finish: set[str] = set()
        for terminal in valid_terminals:
            can_finish |= reachable_from(terminal, backward)
        for state in machine.states:
            if state not in can_finish:
                findings.append(
                    Finding("TRAP", f"state {state} of {name} cannot reach a terminal state", machine.line, subject=(name, state))
                )
    for state in machine.states:
        missing = [event for event in machine.events if (state, event) not in handled]
        if missing and state not in machine.terminals:
            findings.append(
                Finding(
                    "UNHANDLED",
                    f"state {state} of {name} has no transition or handling for {', '.join(missing)}",
                    machine.line,
                    subject=(name, state),
                )
            )
    return findings


def shared_stored_texts(owner: str, members: str, stored: dict[str, str], line: int) -> list[Finding]:
    groups: dict[str, list[str]] = {}
    for member, text in stored.items():
        groups.setdefault(text, []).append(member)
    return [
        Finding(
            "DUPLICATE",
            f"{members} {', '.join(names)} of {owner} share the stored text {text!r}",
            line,
            subject=(owner, *names),
        )
        for text, names in groups.items()
        if len(names) > 1
    ]


def check_enums(module: Module, index: Index) -> list[Finding]:
    findings = []
    for enum in module.enums:
        counts: dict[str, int] = {}
        for value in enum.values:
            counts[value] = counts.get(value, 0) + 1
        for value, count in counts.items():
            if count > 1:
                findings.append(
                    Finding("DUPLICATE", f"value {value} of {enum.name} is listed {count} times", enum.line, subject=(enum.name, value))
                )
        for value in enum.stored:
            if value not in enum.values:
                findings.append(
                    Finding(
                        "UNDEFINED",
                        f"stored text for {value}, which is not a value of {enum.name}",
                        enum.line,
                        subject=(enum.name, value),
                    )
                )
        findings.extend(shared_stored_texts(enum.name, "values", enum.stored, enum.line))
    return findings


@dataclass
class Reduction:
    """The classes of each independent imported part of a configuration whose values lead to the same values that the module reads."""

    # The positions of each imported part with the class of each of its values, empty for a part with too many values.
    parts: list[tuple[list[int], dict[tuple, int]]]
    outside: list[int]
    hidden: set[str]
    # The imported events of each part, which a stuttering reduction replaces with the moves of its classes.
    steps: list[list[Action]] = field(default_factory=list)
    stuttering: bool = False
    # The shadows of each part, which a stuttering reduction takes from every value of a class, and the clauses that take the changes of the reactions over each shadow.
    shadows: list[list[Action]] = field(default_factory=list)
    reactions: dict[int, list[Action]] = field(default_factory=dict)

    def key(self, config: tuple) -> tuple:
        classes = []
        for positions, numbers in self.parts:
            part = tuple(config[position] for position in positions)
            classes.append(numbers.get(part, part))
        return tuple(config[position] for position in self.outside), tuple(classes)


def observed_formulas(module: Module) -> list[Formula]:
    """Returns the formulas that the statements of a module read outside the clauses of its machines and events."""
    formulas = [item.formula for item in (*module.invariants, *module.assertions)]
    formulas += [premise.formula for premise in module.premises if not module.imported(premise.line)]
    return formulas + [condition for scenario in module.scenarios for condition in scenario.given]


def observed_names(module: Module) -> set[str]:
    """Returns the names that the statements of a module read outside the clauses of its machines and events."""
    names = {term for formula in observed_formulas(module) for term in terms(formula)}
    names |= {scenario.machine for scenario in module.scenarios}
    for scenario in module.joint_scenarios:
        names |= {*scenario.start, *scenario.expect}
    return names


def observation(positions: list[int], names: list[str], formulas: list[Formula], read: set[str]) -> Callable[[tuple], tuple]:
    """Returns what the formulas can tell of the values at the positions: whether each comparison of only those values holds, and the values that the rest reads.

    A comparison with a value outside the positions or a quantified variable, and a name that is read without a comparison, show the value itself.
    """
    inside = {names[position]: number for number, position in enumerate(positions)}
    plain: set[str] = set()
    compared: list[Atom | InSet] = []
    keys: set[tuple] = set()

    def visit(formula: Formula, bound: frozenset[str]) -> None:
        if isinstance(formula, (Atom, InSet)):
            sides = [formula.left, formula.right] if isinstance(formula, Atom) else [formula.left]
            mine = [side for side in sides if side in inside]
            if not mine:
                return
            if any(side in bound or (side in names and side not in inside) for side in sides):
                plain.update(mine)
                return
            key = (formula.left, formula.operator, formula.right) if isinstance(formula, Atom) else (formula.left, tuple(formula.values))
            if key not in keys:
                keys.add(key)
                compared.append(formula)
        elif isinstance(formula, (Not, Can, Eventually)):
            visit(formula.operand, bound)
        elif isinstance(formula, (And, Or)):
            for operand in formula.operands:
                visit(operand, bound)
        elif isinstance(formula, Implies):
            visit(formula.premise, bound)
            visit(formula.conclusion, bound)
        elif isinstance(formula, (ForAll, Exists, Count)):
            if isinstance(formula, Count) and formula.bound in inside:
                plain.add(formula.bound)
            visit(formula.body, bound | {formula.variable})
        else:
            assert_never(formula)

    for formula in formulas:
        visit(formula, frozenset())
    named = {side for atom in compared for side in ([atom.left, atom.right] if isinstance(atom, Atom) else [atom.left])}
    plain |= (read & inside.keys()) - named
    shown = sorted(inside[name] for name in plain)

    def label(part: tuple) -> tuple:
        assignment = {name: part[number] for name, number in inside.items()}
        values = tuple(part[number] for number in shown)
        held = []
        for atom in compared:
            if isinstance(atom, InSet):
                held.append(assignment.get(atom.left, atom.left) in atom.values)
                continue
            left, right = assignment.get(atom.left, atom.left), assignment.get(atom.right, atom.right)
            if atom.operator in ORDERINGS:
                held.append(is_number(left) and is_number(right) and ORDERINGS[atom.operator](int(left), int(right)))
            else:
                held.append((left == right) == (atom.operator == "="))
        return values, tuple(held)

    return label


def refined(nodes: list[tuple], edges: dict[tuple, list[tuple]], labels: dict[tuple, tuple]) -> dict[tuple, int]:
    """Splits the nodes until two nodes of one class have the same label and steps into the same classes."""
    classes: dict[tuple, int] = {}
    numbers: dict[tuple, int] = {}
    for node in nodes:
        classes[node] = numbers.setdefault(labels[node], len(numbers))
    count = len(numbers)
    while True:
        numbers = {}
        following = {}
        for node in nodes:
            signature = (classes[node], frozenset(classes[target] for target in edges[node]))
            following[node] = numbers.setdefault(signature, len(numbers))
        if len(numbers) == count:
            return following
        classes, count = following, len(numbers)


def components(nodes: Iterable[tuple], following: Callable[[tuple], Iterable[tuple]]) -> list[list[tuple]]:
    """Returns the strongly connected components of a graph, each after the components that it reaches."""
    order: dict[tuple, int] = {}
    low: dict[tuple, int] = {}
    stack: list[tuple] = []
    waiting: set[tuple] = set()
    result: list[list[tuple]] = []

    def enter(node: tuple) -> tuple[tuple, Iterator[tuple]]:
        order[node] = low[node] = len(order)
        stack.append(node)
        waiting.add(node)
        return node, iter(following(node))

    # Tarjan's algorithm with its own stack, because a path of configurations can be longer than the recursion limit.
    for root in nodes:
        if root in order:
            continue
        work = [enter(root)]
        while work:
            node, targets = work[-1]
            unvisited = None
            for target in targets:
                if target not in order:
                    unvisited = target
                    break
                if target in waiting:
                    low[node] = min(low[node], order[target])
            if unvisited is not None:
                work.append(enter(unvisited))
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[node])
            if low[node] == order[node]:
                component = [stack.pop()]
                while component[-1] != node:
                    component.append(stack.pop())
                waiting.difference_update(component)
                result.append(component)
    return result


def stuttered(nodes: list[tuple], edges: dict[tuple, list[tuple]], labels: dict[tuple, tuple]) -> tuple[dict[tuple, int], set[tuple]]:
    """Splits the nodes into the classes of divergence-preserving branching bisimulation, and returns the nodes that can stay in their class forever.

    Two nodes of one class have the same label, reach the same other classes through steps that stay in their class, and can both stay in it forever or neither can.
    """
    numbers: dict[tuple, int] = {}
    classes = {node: numbers.setdefault(labels[node], len(numbers)) for node in nodes}
    count = len(numbers)
    while True:
        leaving: dict[tuple, frozenset[int]] = {}
        diverging: set[tuple] = set()
        inert = {node: [target for target in edges[node] if classes[target] == classes[node]] for node in nodes}
        for component in components(nodes, inert.__getitem__):
            members = set(component)
            exits: set[int] = set()
            endless = len(component) > 1
            for node in component:
                for target in edges[node]:
                    if classes[target] != classes[node]:
                        exits.add(classes[target])
                    elif target not in members:
                        exits |= leaving[target]
                        endless = endless or target in diverging
                    elif target == node:
                        endless = True
            for node in component:
                leaving[node] = frozenset(exits)
            if endless:
                diverging |= members
        numbers = {}
        following = {node: numbers.setdefault((classes[node], node in diverging, leaving[node]), len(numbers)) for node in nodes}
        if len(numbers) == count:
            return following, diverging
        classes, count = following, len(numbers)


def split_actions(
    module: Module, actions: list[Action], shadows: list[Action], touched: Callable[[Action], set[str]]
) -> tuple[list[Action], list[Action], list[Action], list[Action]]:
    """Returns the actions of the rest of the module, the imported actions, the imported actions that take the changes of a reaction, and their shadows.

    An imported action that takes the changes of a reaction stays apart from the imported part only while its shadow, the action without those changes, changes nothing that the rest of the module changes.
    """

    def cause(action: Action) -> tuple:
        return action.machine, action.origin.line, action.origin.source, action.origin.event

    shadowed: dict[tuple, list[Action]] = {}
    for shadow in shadows:
        shadowed.setdefault(cause(shadow), []).append(shadow)

    def reacting(action: Action) -> bool:
        transition = action.origin
        # A reaction of an imported file to an event of a file that it imports stays apart from that event as a reaction of the module does.
        return module.imported(transition.line) and any(not same_file(module, transition.line, line) for line in transition.reacted)

    def added(action: Action) -> set[str]:
        """Returns the values that only the reactions of an action change."""
        changed_by_cause = {name for shadow in shadowed[cause(action)] for name, _ in shadow.updates}
        return {name for name, _ in action.updates} - changed_by_cause

    # An imported event that reads what the module changes, such as a field that a define of the module binds, joins the rest of the module.
    outer = [action for action in actions if not module.imported(action.origin.line)]
    coupled = [action for action in actions if reacting(action) and cause(action) in shadowed]
    outer += [action for action in actions if reacting(action) and cause(action) not in shadowed]
    inner = [action for action in actions if module.imported(action.origin.line) and not reacting(action)]
    while True:
        changed_outside = set().union(*({name for name, _ in action.updates} | {action.machine} for action in outer)) - {""}
        changed_outside = changed_outside.union(*(added(action) for action in coupled))
        joining = {action.machine or id(action) for action in inner if touched(action) & changed_outside}
        broken = {
            cause(action)
            for action in coupled
            if action.machine in joining or any(touched(shadow) & changed_outside for shadow in shadowed[cause(action)])
        }
        joining |= {action.machine for action in coupled if cause(action) in broken} - {""}
        if not joining and not broken:
            break
        outer += [action for action in inner if (action.machine or id(action)) in joining]
        outer += [action for action in coupled if cause(action) in broken or action.machine in joining]
        inner = [action for action in inner if (action.machine or id(action)) not in joining]
        coupled = [action for action in coupled if cause(action) not in broken and action.machine not in joining]
    shadowing = list({id(shadow): shadow for action in coupled for shadow in shadowed[cause(action)]}.values())
    return outer, inner, coupled, shadowing


def casts(shadow: Action, action: Action) -> bool:
    """Tells whether an action that takes the changes of a reaction is a step of the clause that a shadow stands for."""
    if shadow.origin.line != action.origin.line or shadow.machine != action.machine or shadow.origin.source != action.origin.source:
        return False
    return all(formula in action.guard for formula in shadow.guard)


def reaction_effects(coupled: list[Action], shadows: list[Action]) -> dict[int, tuple]:
    """Returns for each shadow what the actions that take the changes of reactions over it add, which tells its steps apart from others.

    Two shadows whose actions add the same conditions and change the module in the same ways lead to the same futures of the module.
    """
    effects: dict[int, set[tuple]] = {id(shadow): set() for shadow in shadows}
    for action in coupled:
        for shadow in shadows:
            if not casts(shadow, action):
                continue
            added = tuple(sorted(repr(formula) for formula in (*action.guard, *action.after, *action.facts) if formula not in shadow.guard))
            updates = tuple(sorted(repr(item) for item in action.updates if item not in shadow.updates))
            effects[id(shadow)].add((added, updates))
    return {key: (PASSING, tuple(sorted(found))) for key, found in effects.items()}


def imported_reduction(
    module: Module,
    names: list[str],
    rigid: list[str],
    actions: list[Action],
    starts: list[tuple],
    mixed: list[set[str]],
    successors: Callable[[tuple, list[Action]], Iterator[tuple[Action, tuple]]],
    read: Callable[[Action], set[str]],
    stuttering: bool = False,
    formulas: Callable[[Action], list[Formula]] | None = None,
    shadows: list[Action] | None = None,
) -> Reduction | None:
    """Groups the imported parts of the configurations whose futures the module cannot tell apart, or returns None when it cannot.

    The imported part holds the machines and values that imported events change without reading what the module changes.
    The rest of the module only reads that part, so two imported parts that give it the same values and step into the same groups lead to the same findings.
    A stuttering reduction also groups the parts that reach the same groups only after imported events that change no value the module reads.
    """

    def touched(action: Action) -> set[str]:
        return read(action) | {name for name, _ in action.updates}

    outer, inner, reacting, shadowing = split_actions(module, actions, shadows or [], touched)
    fair = {machine for _, machine, _, _ in module.fair}
    if not inner and not shadowing or any(action.machine.split(".")[-1] in fair for action in (*inner, *shadowing)):
        return None
    # The shadows tell apart where an imported event that a reaction answers can happen, so the module reads only the conditions that the reactions add.
    shadowed = [formula for shadow in shadowing for formula in (*shadow.guard, *shadow.after, *shadow.facts)]
    added = [formula for action in reacting for formula in (*action.guard, *action.after, *action.facts) if formula not in shadowed]
    read_here = observed_names(module).union(*(read(action) for action in outer), {term for formula in added for term in terms(formula)})
    reading = [*observed_formulas(module), *(formula for action in outer for formula in (formulas(action) if formulas else [])), *added]
    labeled = reaction_effects(reacting, shadowing)
    inner_steps = inner
    inner = [*inner, *shadowing]
    inside = set().union(*(touched(action) for action in inner))
    # A fixed value that only the assumptions of the start read tells no configuration apart once the start is chosen.
    inside |= {name for name in rigid if name not in read_here}
    inside &= set(names)
    # An invariant that reads a value an imported event chooses depends on that event and not only on the configuration.
    if any(enums & set(action.free) for action in inner for enums in mixed):
        return None
    observed = inside & read_here
    if observed == inside:
        return None
    # Imported machines that share no value step independently, so each group of them is enumerated and grouped on its own.
    owners = {name: name for name in inside}

    def owner(name: str) -> str:
        while owners[name] != name:
            name = owners[name]
        return name

    for action in inner:
        shared = sorted(touched(action) & inside)
        for name in shared[1:]:
            owners[owner(name)] = owner(shared[0])
    groups: dict[str, list[int]] = {}
    for position, name in enumerate(names):
        if name in inside:
            groups.setdefault(owner(name), []).append(position)
    parts = []
    shown = {position for position, name in enumerate(names) if name in observed}
    fixed = {position for position, name in enumerate(names) if name in rigid}
    stepping = []
    casting: list[list[Action]] = []
    for positions in groups.values():
        steps = [action for action in inner if touched(action) & {names[position] for position in positions}]
        if stuttering:
            label = observation(positions, names, reading, read_here)
            classes = stuttering_classes(positions, starts, steps, label, fixed, successors, labeled)
        else:
            classes = part_classes(positions, starts, steps, shown, successors, labeled)
        parts.append((positions, classes))
        # A shadow only tells the classes apart, and the clause that takes the changes of the reaction makes the actual step.
        stepping.append([action for action in steps if id(action) not in labeled and action in inner_steps] if classes else [])
        casting.append([action for action in steps if id(action) in labeled] if classes else [])
    if all(len(set(classes.values())) == len(classes) for _, classes in parts):
        return None
    outside = [position for position, name in enumerate(names) if name not in inside]
    reactions = {id(shadow): [action for action in reacting if casts(shadow, action)] for shadow in shadowing}
    return Reduction(parts, outside, inside - observed, stepping, stuttering, casting, reactions)


def part_classes(
    positions: list[int],
    starts: list[tuple],
    steps: list[Action],
    shown: set[int],
    successors: Callable[[tuple, list[Action]], Iterator[tuple[Action, tuple]]],
    labeled: dict[int, tuple] | None = None,
) -> dict[tuple, int]:
    """Enumerates the values at the positions that the steps reach from the starts and groups them, or returns no groups past the limit."""
    template = starts[0]

    def full(part: tuple) -> tuple:
        config = list(template)
        for position, value in zip(positions, part):
            config[position] = value
        return tuple(config)

    first = list(dict.fromkeys(tuple(config[position] for position in positions) for config in starts))
    edges: dict[tuple, list[tuple]] = {}
    passing: dict[tuple, tuple] = {}
    queue = deque(first)
    found = set(first)
    while queue:
        part = queue.popleft()
        targets = edges[part] = []
        for action, successor in successors(full(part), steps):
            target = tuple(successor[position] for position in positions)
            targets.append(through(action, target, labeled, edges, passing))
            if target not in found:
                found.add(target)
                queue.append(target)
                if len(found) > SYSTEM_LIMIT:
                    return {}
    labels = {part: passing.get(part) or tuple(value for position, value in zip(positions, part) if position in shown) for part in edges}
    classes = refined(list(edges), edges, labels)
    return {part: number for part, number in classes.items() if part not in passing}


def through(
    action: Action, target: tuple, labeled: dict[int, tuple] | None, edges: dict[tuple, list[tuple]], passing: dict[tuple, tuple]
) -> tuple:
    """Returns the node that a step leads to, which for a labeled step is a node of its own that only steps with its label enter.

    Two values that the shadows of different reactions lead to the same class stay apart, because the reactions change the module in different ways.
    """
    label = labeled.get(id(action)) if labeled else None
    if label is None:
        return target
    node = (*label, target)
    edges[node] = [target]
    passing[node] = label
    return node


def stuttering_classes(
    positions: list[int],
    starts: list[tuple],
    steps: list[Action],
    label: Callable[[tuple], tuple],
    fixed: set[int],
    successors: Callable[[tuple, list[Action]], Iterator[tuple[Action, tuple]]],
    labeled: dict[int, tuple] | None = None,
) -> dict[tuple, int]:
    """Groups the values at the positions that the steps reach from the starts by the labels that they can lead to, or returns no groups past the limit.

    The steps never change a fixed value, so the values reached from each combination of fixed values are grouped on their own first.
    The groups of every combination then form one smaller graph, whose own grouping joins the alike groups of different combinations.
    """
    template = starts[0]

    def full(part: tuple) -> tuple:
        config = list(template)
        for position, value in zip(positions, part):
            config[position] = value
        return tuple(config)

    kept = [number for number, position in enumerate(positions) if position in fixed]
    worlds: dict[tuple, list[tuple]] = {}
    for config in starts:
        part = tuple(config[position] for position in positions)
        worlds.setdefault(tuple(part[number] for number in kept), []).append(part)
    local: dict[tuple, tuple[int, int]] = {}
    joined: dict[tuple[int, int], list[tuple[int, int]]] = {}
    joined_labels: dict[tuple[int, int], tuple] = {}
    for world, first in enumerate(worlds.values()):
        edges: dict[tuple, list[tuple]] = {}
        passing: dict[tuple, tuple] = {}
        queue = deque(dict.fromkeys(first))
        found = set(queue)
        while queue:
            part = queue.popleft()
            targets = edges[part] = []
            for action, successor in successors(full(part), steps):
                target = tuple(successor[position] for position in positions)
                targets.append(through(action, target, labeled, edges, passing))
                if target not in found:
                    found.add(target)
                    queue.append(target)
                    if len(found) > SYSTEM_LIMIT:
                        return {}
        labels = {part: passing.get(part) or label(part) for part in edges}
        classes, diverging = stuttered(list(edges), edges, labels)
        for part, number in classes.items():
            node = (world, number)
            if part not in passing:
                local[part] = node
            joined_labels[node] = labels[part]
            targets = joined.setdefault(node, [])
            # A class that its parts can stay in forever keeps a step to itself, so the joined graph keeps that it can.
            targets += [(world, classes[target]) for target in edges[part] if classes[target] != number or part in diverging]
        if len(joined) > SYSTEM_LIMIT:
            return {}
    nodes = list(joined)
    final, _ = stuttered(nodes, {node: list(dict.fromkeys(targets)) for node, targets in joined.items()}, joined_labels)
    return {part: final[node] for part, node in local.items()}


def interchangeable(module: Module, index: Index) -> dict[str, list[str]]:
    """Returns the values that no statement names alone and that belong to the same enums and listed sets, each with the values that it can be swapped with.

    Swapping such values in every enum at once maps each run of the module to a run with the same findings.
    """
    found = module.mentions or mentions(module)
    # An instance of an entity owns the variables named after it, so a reference to it is never swapped.
    instances = {name.split(".")[0] for name in index.enums if "." in name}
    owners: dict[str, list[tuple[str, ...]]] = {}
    for domain in dict.fromkeys(tuple(definition.values) for definition in index.enums.values()):
        for value in domain:
            owners.setdefault(value, []).append(domain)
    groups: dict[tuple, list[str]] = {}
    for value, domains in owners.items():
        if value not in found.named and value not in instances and value != NONE and not is_number(value):
            sets = tuple(sorted(tuple(sorted(listed)) for listed in found.listed.get(value, ())))
            groups.setdefault((tuple(domains), sets), []).append(value)
    return {value: group for group in groups.values() if len(group) > 1 for value in group}


def first_of_swaps(values: Iterable[str], swaps: dict[str, list[str]]) -> bool:
    """Tells whether values take the swappable values of each group in the order of the group, which one combination of each swapped set does."""
    used: dict[int, int] = {}
    for value in values:
        group = swaps.get(value)
        if group is None:
            continue
        count = used.get(id(group), 0)
        if group.index(value) > count:
            return False
        if group.index(value) == count:
            used[id(group)] = count + 1
    return True


def fixed_worlds(
    rigid: list[str], domains: list[list[str]], filters: list[Formula], index: Index, swaps: dict[str, list[str]] | None = None
) -> Iterator[tuple[str, ...]]:
    """Yields the combinations of fixed values that the formulas over them allow, testing each formula once its values are chosen.

    With values that can be swapped, it yields one combination of each set that swapping them maps into each other, which takes them in their order.
    """
    order = list(dict.fromkeys([*(name for formula in filters for name in sorted(free_enums(formula, index)) if name in rigid), *rigid]))
    position = {name: number for number, name in enumerate(order)}
    tests: dict[int, list[Formula]] = {}
    for formula in filters:
        tests.setdefault(max((position[name] for name in free_enums(formula, index) if name in position), default=0), []).append(formula)
    values = dict(zip(rigid, domains))
    chosen: dict[str, str] = {}
    swapping = swaps or {}
    # The number of values of each group of swappable values that the chosen combination already uses.
    used: dict[int, int] = {}

    def descend(depth: int) -> Iterator[tuple[str, ...]]:
        if depth == len(order):
            yield tuple(chosen[name] for name in rigid)
            return
        for value in values[order[depth]]:
            group = swapping.get(value)
            fresh = group is not None and group.index(value) == used.get(id(group), 0)
            if group is not None and group.index(value) > used.get(id(group), 0):
                continue
            chosen[order[depth]] = value
            if all(evaluate(formula, chosen, {}, index) for formula in tests.get(depth, [])):
                if fresh:
                    used[id(group)] = used.get(id(group), 0) + 1
                yield from descend(depth + 1)
                if fresh:
                    used[id(group)] -= 1
        chosen.pop(order[depth], None)

    return descend(0)


def check_system(module: Module, index: Index, force: bool = False) -> list[Finding]:
    machines = [machine for machine in module.machines if machine.initial in machine.states]
    counters = [(machine.name, counter) for machine in machines for counter in machine.counters]
    rigid = [name for name in module.rigid if name in index.enums]
    mutable = {name: start for name, start in module.mutable.items() if name in index.enums}
    interesting = {machine.name for machine in machines} | {counter for _, counter in counters} | set(mutable) | set(rigid)
    clauses = [(machine.name, transition) for machine in machines for transition in machine.transitions]
    clauses += [("", transition) for request in module.requests for transition in request.transitions]
    guarded = any(guard_enums(transition.conditions, index) & interesting for _, transition in clauses)
    settled = [formula for formula, enums in index.obligation_terms if enums and enums <= set(rigid)]
    obligations = list(zip(module.invariants, index.obligation_terms))
    watched = [
        (invariant, formula)
        for invariant, (formula, enums) in obligations
        if enums and enums <= interesting and not enums <= set(rigid)
    ]
    mixed = [
        (invariant, formula, enums)
        for invariant, (formula, enums) in obligations
        if enums & interesting and not enums <= interesting
    ]
    pruning = [
        (premise, formula, enums)
        for premise, (formula, enums) in zip(module.premises, index.premise_terms)
        if enums & interesting
    ]
    needed = machines and (counters or guarded or watched or mixed or pruning or rigid)
    # The findings of imported machines belong to their files, so a module that only reads them has nothing to enumerate for.
    own = [item for item in (*machines, *module.requests, *module.premises) if not module.imported(item.line)]
    if not force and not (own or module.invariants or module.assertions):
        return []
    if not (force and machines) and not needed and not module.assertions:
        return []
    counter_order = [counter for _, counter in counters]
    limits = {counter: machine.counters[counter] for machine in machines for counter in machine.counters}
    bounds = {counter: constant for machine in machines for counter, constant in machine.counter_bounds.items()}
    seen: dict[tuple, tuple | None] = {}
    steps: dict[tuple, str] = {}
    findings: list[Finding] = []
    reported_overflow: set[tuple[str, int]] = set()
    violated: set[int] = set()
    broken: set[int] = set()
    behind: dict[tuple, list[tuple]] = {}
    known_worlds: dict[frozenset[str], tuple[list[dict[str, str]] | None, list[Formula]]] = {}
    scopes: dict[int, list[dict[str, str]]] = {}
    # The facts that an enabling combination keeps together with the values of the configuration, by action.
    joint_facts: dict[int, list[Formula]] = {}
    solved_actions: set[int] = set()
    actions: list[Action] = []

    def block(variables: set[str], formulas: list[Formula]) -> Block:
        chosen = closure(index, variables)
        facts = [formula for formula, enums in index.invariant_terms if enums and enums <= chosen]
        return sorted(chosen - interesting), [*facts, *formulas]

    edges = entering(machines, module.requests)
    # The clauses of imported events without the changes of the reactions to them, which only the grouping of imported states reads.
    shadows: list[Action] = []
    shadow_clauses = [(machine.name, transition, shadows) for machine in machines for transition in machine.shadows]
    shadow_clauses += [("", transition, shadows) for request in module.requests for transition in request.shadows]
    for owner, transition, listed in [*((owner, transition, actions) for owner, transition in clauses), *shadow_clauses]:
        others = {other.name for other in machines} - {owner}
        written = [(name, Assign(value)) for name, value in transition.updates if name in mutable or name in others]
        # A clause of an event without a machine that changes nothing leaves every configuration as it is.
        if not owner and not written:
            continue
        changed = {owner, *(counter for counter, _, _ in transition.effects), *(name for name, _ in written)}
        variables = guard_enums(transition.conditions, index) - interesting
        for *_, enums in (*mixed, *pruning):
            if enums & changed:
                variables |= enums - interesting
        key = frozenset(variables)
        if key not in known_worlds:
            known_worlds[key] = open_worlds(index, variables, interesting) if variables else ([{}], [])
        scope, deferred = known_worlds[key]
        # The solver finds the combinations of a clause that has too many of them to enumerate, one configuration at a time.
        solving = scope is None
        if scope is None:
            scope = [{}]
        updates: list[tuple[str, Update]] = [*([(owner, Assign(transition.target))] if owner else []), *written]
        for counter, operator, amount in transition.effects:
            if counter not in limits:
                continue
            ceiling = bounds[counter] if bounds.get(counter) in index.enums else str(limits[counter])
            updates.append((counter, Assign(str(amount)) if operator == "=" else Increase(amount, ceiling)))
        free, facts = block(variables, [])
        known = closure(index, variables) | interesting
        # An assumption holds at the start and after every step that changes what it reads, so a step that changes none of it keeps it.
        after = [formula for _, formula, enums in pruning if enums <= known and enums & changed]
        label = f"{owner}: {transition.event}" if owner else transition.event
        listed.append(Action(label, owner, transition, transition.conditions, updates, free, facts, after))
        scopes[id(listed[-1])] = scope
        joint_facts[id(listed[-1])] = deferred
        if solving:
            solved_actions.add(id(listed[-1]))
    names = [*(machine.name for machine in machines), *counter_order, *mutable, *rigid]
    positions = {id(action): position for position, action in enumerate(actions)}
    system = System(names, rigid, interesting, seen, steps, behind, actions)
    describe_path = system.path

    # Every start tests the same open values, so their combinations are enumerated once for each set of values.
    known_scopes: dict[frozenset[str], list[dict[str, str]] | None] = {}

    def open_scope(variables: set[str]) -> list[dict[str, str]] | None:
        key = frozenset(variables)
        if key not in known_scopes:
            known_scopes[key] = worlds(index, variables) if variables else [{}]
        return known_scopes[key]

    def start_problem(start: dict[str, str]) -> Finding | None:
        for invariant, _, enums in mixed:
            scope = open_scope(enums - interesting)
            if scope is not None and not any(agrees(world, start) for world in scope):
                message = f"no enum values satisfy the invariants at the start ({describe(start)})"
                return Finding(
                    "INVARIANT_VIOLATED", message, index.fact_line, subject=(invariant.name,), witness=Witness(start, [])
                )
        for premise, formula, enums in pruning:
            scope = open_scope(enums - interesting)
            if scope is not None and not any(
                agrees(world, start) and evaluate(formula, {**world, **start}, {}, index) for world in scope
            ):
                return Finding(
                    "CONTRADICTION",
                    f"the assumptions rule out the start ({describe(start)})",
                    index.fact_line,
                    subject=(premise.name,),
                    witness=Witness(start, []),
                )
        return None

    domains = [index.enums[name].values for name in rigid]
    size = 1
    for domain in domains:
        size *= len(domain)
    fixed_values: Iterable[tuple[str, ...]] = product(*domains) if size <= SYSTEM_LIMIT else ()
    if size > SYSTEM_LIMIT:
        # The assumptions over fixed values alone can allow few of their combinations even when all of them are too many.
        filters = [*settled, *(formula for _, formula, enums in pruning if enums <= set(rigid))]
        allowed = list(islice(fixed_worlds(rigid, domains, filters, index), SYSTEM_LIMIT + 1))
        swaps = interchangeable(module, index) if len(allowed) > SYSTEM_LIMIT else {}
        if swaps:
            # Fixed values that no statement names stand for each other, so one combination of those that swapping them relates is enough.
            allowed = list(islice(fixed_worlds(rigid, domains, filters, index, swaps), SYSTEM_LIMIT + 1))
        if len(allowed) <= SYSTEM_LIMIT:
            size, fixed_values = len(allowed), allowed
    problems = []
    for fixed in fixed_values:
        initial = (*(machine.initial for machine in machines), *("0" for _ in counter_order), *mutable.values(), *fixed)
        start = system.assignment(initial)
        if not all(evaluate(formula, start, {}, index) for formula in settled):
            continue
        problem = start_problem(start)
        if problem is None:
            seen[initial] = None
        else:
            problems.append(problem)
    if not seen and size <= SYSTEM_LIMIT:
        message = "no values of the fixed fields satisfy the invariants"
        findings.append(problems[0] if problems else Finding("CONTRADICTION", message, index.fact_line, subject=tuple(rigid)))
    queue = deque(seen)

    def solved() -> list[Finding]:
        openings = [([], settled)]
        openings += [block(enums - interesting, []) for _, _, enums in mixed]
        openings += [block(enums - interesting, [formula]) for _, formula, enums in pruning]
        opening = {machine.name: machine.initial for machine in machines}
        opening.update({counter: "0" for counter in counter_order})
        opening.update(mutable)
        values = {name: definition.values for name, definition in index.enums.items()}
        index.symbolic = TransitionSystem(values, [*opening, *rigid], opening, openings, actions)
        result = [
            Finding(
                "TOO_LARGE",
                "the combined state space is too large to enumerate, so only invariants over machine states,"
                " unreachable states, and assertions without can were checked",
                machines[0].line,
                subject=tuple(machine.name for machine in machines),
            )
        ]
        for position, (invariant, formula) in enumerate(watched):
            if position in violated:
                continue
            answer = index.symbolic.reach(([], [Not(formula)]))
            if answer is True:
                result.append(
                    Finding(
                        "TOO_LARGE", f"the solver could not decide invariant {invariant.name}", invariant.line, subject=(invariant.name,)
                    )
                )
            elif answer:
                route, state = answer
                result.append(
                    Finding(
                        "INVARIANT_VIOLATED",
                        f"invariant {invariant.name} over machine states fails after: {solved_path(route, state, rigid)} ({describe(state)})",
                        invariant.line,
                        subject=(invariant.name,),
                        witness=Witness(state, list(route)),
                    )
                )
        for machine in machines:
            forward: dict[str, set[str]] = {}
            for transition in machine.transitions:
                forward.setdefault(transition.source, set()).add(transition.target)
            for source, target in edges.get(machine.name, ()):
                forward.setdefault(source, set()).add(target)
            for state in machine.states:
                if machine.replica or module.imported(machine.line) or state not in reachable_from(machine.initial, forward):
                    continue
                answer = index.symbolic.reach(([], [Atom(machine.name, "=", state)]))
                if answer is True:
                    message = f"the solver could not decide whether state {state} of {machine.name} is reached"
                    result.append(Finding("TOO_LARGE", message, machine.line, subject=(machine.name, state)))
                elif answer is False:
                    result.append(
                        Finding(
                            "UNREACHABLE",
                            f"state {state} of {machine.name} is never reached once guards and counters are applied",
                            machine.line,
                            subject=(machine.name, state),
                        )
                    )
        return result

    if size > SYSTEM_LIMIT:
        return findings + solved()

    # The enum combinations that enable an action depend only on the values that its combinations, guard, and changes read.
    reading: dict[int, list[str]] = {}
    guarded_by: dict[int, list[str]] = {}
    settled_guards: dict[int, tuple[list[Formula], list[Formula]]] = {}
    tested: dict[int, tuple[list[Formula], list[Formula]]] = {}
    kept_by: dict[int, list[str]] = {}
    for action in (*actions, *shadows):
        scope = scopes[id(action)]
        known = (set(action.free) if id(action) in solved_actions else set(scope[0]) if scope else set()) | set(names)
        guard = [condition for condition in action.guard if free_enums(condition, index) <= known]
        joint_facts[id(action)] = [fact for fact in joint_facts[id(action)] if free_enums(fact, index) <= known]
        kept_by[id(action)] = [name for name in names if name in guard_enums(joint_facts[id(action)], index)]
        later = [formula for formula in action.after if free_enums(formula, index) <= known]
        guarding = (set(scope[0]) if scope else set()) | guard_enums([*guard, *joint_facts[id(action)]], index)
        read = guarding | guard_enums(later, index)
        for name, update in action.updates:
            if isinstance(update, Increase):
                read |= {name, update.ceiling}
        guarded_by[id(action)] = [name for name in names if name in guarding]
        alone = [condition for condition in guard if free_enums(condition, index) <= set(names)]
        settled_guards[id(action)] = (alone, [condition for condition in guard if condition not in alone])
        reading[id(action)] = [name for name in names if name in read]
        tested[id(action)] = (guard, later)
    opened: dict[tuple, list[dict[str, str]]] = {}
    enabled: dict[tuple, tuple[list[dict[str, str]], dict[str, str], list[str]]] = {}
    # Actions that read the same values share their combinations, so the combinations that the facts keep are shared by those values.
    kept: dict[tuple, list[dict[str, str]]] = {}

    def consistent(action: Action, assignment: dict[str, str]) -> list[dict[str, str]]:
        """Returns the combinations of an action that the facts which also read the configuration keep."""
        facts = joint_facts[id(action)]
        key = (id(scopes[id(action)]), *(assignment[name] for name in kept_by[id(action)]))
        if key not in kept:
            kept[key] = [s for s in scopes[id(action)] if all(evaluate(fact, {**s, **assignment}, {}, index) for fact in facts)]
        return kept[key]

    values = {name: definition.values for name, definition in index.enums.items()}
    undecided: set[int] = set()
    # The findings about actions that the solver could not decide, which hold whatever the enumeration groups.
    unsure: set[int] = set()
    breaking: dict[tuple, dict[str, str] | None] = {}

    def premises_of(action: Action, assignment: dict[str, str], after: dict[str, str] | None) -> list[tuple[Formula, dict[str, str]]]:
        """Returns the guard and the facts of an action over its configuration, and the conditions after it once it is applied."""
        guard, later = tested[id(action)]
        constraints = [(formula, assignment) for formula in (*guard, *action.facts)]
        return constraints + [(formula, {**assignment, **after}) for formula in later] if after is not None else constraints

    def give_up(action: Action) -> None:
        transition = action.origin
        if transition.line in undecided:
            return
        undecided.add(transition.line)
        owner = action.machine
        label = f"{transition.source} -> {transition.target} on {transition.event} of {owner}" if owner else transition.event
        findings.append(
            Finding(
                "TOO_LARGE",
                f"the solver could not decide which enum combinations enable {label}",
                transition.line,
                subject=(owner, transition.source, transition.event, transition.target) if owner else (transition.event,),
            )
        )
        unsure.add(id(findings[-1]))

    def solve_enabling(action: Action, assignment: dict[str, str]) -> tuple[list[dict[str, str]], dict[str, str], list[str]]:
        """Finds the smallest enum combination that enables an action whose combinations are too many to enumerate."""
        try:
            world = find_bound_world(values, premises_of(action, assignment, None), action.free)
            if world is None:
                return [], {}, []
            after, overflowing = action.apply(assignment)
            if not overflowing and tested[id(action)][1]:
                world = find_bound_world(values, premises_of(action, assignment, after), action.free)
            return ([] if world is None else [world]), after, overflowing
        except Undecided:
            give_up(action)
            return [{}], *action.apply(assignment)

    def solve_breaking(action: Action, assignment: dict[str, str], after: dict[str, str], formula: Formula) -> dict[str, str] | None:
        """Finds an enum combination that enables an action and breaks an invariant over its result."""
        try:
            return find_bound_world(values, [*premises_of(action, assignment, after), (Not(formula), {**assignment, **after})], action.free)
        except Undecided:
            give_up(action)
            return None

    def enable(action: Action, assignment: dict[str, str]) -> tuple[list[dict[str, str]], dict[str, str], list[str]]:
        """Returns the enum combinations that enable an action in a configuration, its changes, and the counters that overflow."""
        key = (id(action), *(assignment[name] for name in reading[id(action)]))
        if key in enabled:
            return enabled[key]
        if id(action) in solved_actions:
            enabled[key] = solve_enabling(action, assignment)
            return enabled[key]
        guard, later = tested[id(action)]
        # The guard reads fewer values than the changes and the conditions after them, so its result repeats across more configurations.
        guarded = (id(action), *(assignment[name] for name in guarded_by[id(action)]))
        if guarded not in opened:
            # A condition that reads only the configuration decides the action once, before any combination is tried.
            own, mixed_guard = settled_guards[id(action)]
            if not all(evaluate(condition, assignment, {}, index) for condition in own):
                opened[guarded] = []
            else:
                combinations = consistent(action, assignment)
                opened[guarded] = [s for s in combinations if all(evaluate(c, {**s, **assignment}, {}, index) for c in mixed_guard)]
        opening = opened[guarded]
        after, overflowing = action.apply(assignment) if opening else ({}, [])
        if opening and not overflowing:
            opening = [
                scope
                for scope in opening
                if all(evaluate(formula, {**scope, **assignment, **after}, {}, index) for formula in later)
            ]
        enabled[key] = (opening, after, overflowing)
        return enabled[key]

    def successors(config: tuple, chosen: list[Action]) -> Iterator[tuple[Action, tuple]]:
        assignment = system.assignment(config)
        for action in chosen:
            if action.machine and action.origin.source != assignment[action.machine]:
                continue
            opening, after, overflowing = enable(action, assignment)
            if opening and not overflowing:
                yield action, tuple(after.get(name, value) for name, value in zip(names, config))

    def reads(action: Action) -> set[str]:
        return {*reading[id(action)], *([action.machine] if action.machine else [])}

    def conditions(action: Action) -> list[Formula]:
        return [*action.guard, *action.after, *action.facts, *joint_facts[id(action)]]

    def chosen_of(action: Action, opening: list[dict[str, str]], assignment: dict[str, str]) -> tuple[tuple[str, str], ...]:
        read = set(action.free) | set(module.choices)
        return tuple(sorted((name, value) for name, value in {**opening[0], **assignment}.items() if name in read))

    starts = list(seen)
    explored = len(findings)

    def explore(reduction: Reduction | None) -> bool:
        """Enumerates the configurations from the starts, or returns False once they pass the limit."""
        if reduction is not None:
            system.hidden = reduction.hidden
            firsts: dict[tuple, tuple] = {}
            for config in list(seen):
                if firsts.setdefault(reduction.key(config), config) != config:
                    del seen[config]
        queue = deque(seen)
        representatives: dict[tuple, tuple] = {} if reduction is None else {reduction.key(config): config for config in seen}
        stuttering = reduction if reduction is not None and reduction.stuttering else None
        inner = set() if stuttering is None else {id(action) for steps in stuttering.steps for action in steps}
        exits_of: dict[tuple[int, tuple], list[tuple[list[tuple[Action, tuple]], Action, tuple]]] = {}

        def part_exits(number: int, part: tuple) -> list[tuple[list[tuple[Action, tuple]], Action, tuple]]:
            """Returns a path through imported events that keep the class of a part to a step into each other class, and to each step that can repeat in it."""
            assert stuttering is not None
            if (number, part) in exits_of:
                return exits_of[(number, part)]
            places, classes = stuttering.parts[number]
            home = classes[part]
            parents: dict[tuple, tuple[tuple, Action] | None] = {part: None}
            inert: dict[tuple, list[tuple[Action, tuple]]] = {}
            leaving: dict[object, tuple[tuple, Action, tuple]] = {}
            queue = deque([part])
            while queue:
                current = queue.popleft()
                config = list(starts[0])
                for position, value in zip(places, current):
                    config[position] = value
                inert[current] = []
                for action, successor in successors(tuple(config), [*stuttering.steps[number], *stuttering.shadows[number]]):
                    target = tuple(successor[position] for position in places)
                    if id(action) in stuttering.reactions:
                        # A value of the class that a hidden step reaches can take an imported event that a reaction answers.
                        leaving.setdefault((PASSING, id(action), classes[target]), (current, action, target))
                        continue
                    if classes[target] != home:
                        leaving.setdefault(classes[target], (current, action, target))
                        continue
                    inert[current].append((action, target))
                    if target not in parents:
                        parents[target] = (current, action)
                        queue.append(target)
            found = list(leaving.values())
            repeating: dict[str, tuple[tuple, Action, tuple]] = {}
            for component in components(inert, lambda node: [target for _, target in inert[node]]):
                for node in component:
                    for action, target in inert[node]:
                        if target in component and (len(component) > 1 or target == node):
                            repeating.setdefault(action.label, (node, action, target))
            result = []
            for source, action, target in [*found, *repeating.values()]:
                path: list[tuple[Action, tuple]] = []
                node = source
                while (parent := parents[node]) is not None:
                    path.append((parent[1], node))
                    node = parent[0]
                result.append((list(reversed(path)), action, target))
            exits_of[(number, part)] = result
            return result

        def follow(config: tuple, action: Action, source: tuple, before: list[Move], queue: deque) -> bool:
            """Applies an action in the configuration that the moves before it lead to, or returns False once the configurations pass the limit."""
            transition = action.origin
            assignment = system.assignment(source)
            opening, after, overflowing = enable(action, assignment)
            if not opening:
                return True
            for counter in overflowing:
                key = (counter, transition.line)
                if key not in reported_overflow and not module.imported(transition.line):
                    reported_overflow.add(key)
                    findings.append(
                        Finding(
                            "OVERFLOW",
                            f"{counter} can exceed {bounds.get(counter, limits[counter])} on {transition.source} -> {transition.target}"
                            f" on {transition.event} after: {describe_path(config)}",
                            transition.line,
                            subject=(action.machine, transition.source, transition.event, transition.target, counter),
                            witness=system.witness(config),
                        )
                    )
            if overflowing:
                return True
            successor = tuple(after.get(name, value) for name, value in zip(names, source))
            if reduction is not None:
                # A configuration whose imported part acts like that of a configuration already found stands for it.
                successor = representatives.setdefault(reduction.key(successor), successor)
            behind.setdefault(successor, []).append(config)
            system.ahead.setdefault(config, []).append((action.label, successor))
            move = Move(positions[id(action)], successor, chosen_of(action, opening, assignment), tuple(before))
            system.moves.setdefault(config, []).append(move)
            for position, (invariant, formula, enums) in enumerate(mixed):
                if position in broken:
                    continue
                candidates = opening
                # One enabling combination stands for all of them, so the solver looks for one that breaks the invariant.
                if id(action) in solved_actions and enums <= set(action.free) | set(names):
                    read = (id(action), position, *(assignment[name] for name in names if name in enums or name in reading[id(action)]))
                    if read not in breaking:
                        breaking[read] = solve_breaking(action, assignment, after, formula)
                    found = breaking[read]
                    candidates = [] if found is None else [found]
                for scope in candidates:
                    result = {**scope, **assignment, **after}
                    if enums <= result.keys() and not evaluate(formula, result, {}, index):
                        broken.add(position)
                        taken = [*(actions[step.action].label for step in before), action.label]
                        path = " -> ".join(taken) if seen[config] is None else " -> ".join([describe_path(config), *taken])
                        findings.append(
                            Finding(
                                "INVARIANT_VIOLATED",
                                f"invariant {invariant.name} over machine states and enum values fails after: {path}"
                                f" ({describe(result)})",
                                invariant.line,
                                subject=(invariant.name,),
                                witness=Witness(
                                    result,
                                    [*system.labels(config), *taken],
                                    [*system.route(config), *(system.step(step) for step in unfold([move]))],
                                ),
                            )
                        )
                        break
            if successor not in seen:
                seen[successor] = config
                steps[successor] = action.label
                queue.append(successor)
                if len(seen) > SYSTEM_LIMIT:
                    return False
            return True

        while queue:
            config = queue.popleft()
            assignment = system.assignment(config)
            for position, (invariant, formula) in enumerate(watched):
                if position not in violated and not evaluate(formula, assignment, {}, index):
                    violated.add(position)
                    findings.append(
                        Finding(
                            "INVARIANT_VIOLATED",
                            f"invariant {invariant.name} over machine states fails after: {describe_path(config)} ({describe(assignment)})",
                            invariant.line,
                            subject=(invariant.name,),
                            witness=system.witness(config, assignment),
                        )
                    )
            for action in actions:
                if id(action) in inner or (action.machine and action.origin.source != assignment[action.machine]):
                    continue
                if not follow(config, action, config, [], queue):
                    return False
            if stuttering is None:
                continue
            for number, (positions_of_part, _) in enumerate(stuttering.parts):
                if not stuttering.steps[number]:
                    continue
                part = tuple(config[position] for position in positions_of_part)
                for path, action, _ in part_exits(number, part):
                    source = config
                    before = []
                    for step, reached in path:
                        stepping = system.assignment(source)
                        opening, _, _ = enable(step, stepping)
                        changed = list(source)
                        for position, value in zip(positions_of_part, reached):
                            changed[position] = value
                        source = tuple(changed)
                        before.append(Move(positions[id(step)], source, chosen_of(step, opening, stepping)))
                    # A shadow stands for the clauses that take the changes of the reactions, which make the actual steps.
                    for taken in stuttering.reactions.get(id(action), [action]):
                        if not follow(config, taken, source, before, queue):
                            return False
        return True

    def restart(chosen: list[tuple]) -> None:
        """Forgets the configurations that an enumeration found, keeping the chosen starts and the findings about the solver."""
        seen.clear()
        seen.update(dict.fromkeys(chosen))
        steps.clear()
        behind.clear()
        system.ahead.clear()
        system.moves.clear()
        violated.clear()
        broken.clear()
        reported_overflow.clear()
        findings[explored:] = [finding for finding in findings[explored:] if id(finding) in unsure]

    observed_mixed = [enums for _, _, enums in mixed]
    reduction = imported_reduction(module, names, rigid, actions, starts, observed_mixed, successors, reads, shadows=shadows) if seen else None
    if not explore(reduction):
        # Fixed values that no statement names stand for each other, so one start of the starts that swapping them relates is enough.
        swaps = interchangeable(module, index) if rigid else {}
        chosen = [start for start in starts if first_of_swaps(start[len(start) - len(rigid) :], swaps)]
        # Imported events that change no value the module reads can still tell apart the classes of the first grouping.
        stuttering = (
            imported_reduction(module, names, rigid, actions, chosen, observed_mixed, successors, reads, True, conditions, shadows)
            if chosen
            else None
        )
        if stuttering is None and len(chosen) == len(starts):
            return findings + solved()
        restart(chosen)
        if not explore(stuttering):
            return findings + solved()
    for number, machine in enumerate(machines):
        if machine.replica or module.imported(machine.line):
            continue
        forward: dict[str, set[str]] = {}
        backward: dict[str, set[str]] = {}
        for transition in machine.transitions:
            forward.setdefault(transition.source, set()).add(transition.target)
            backward.setdefault(transition.target, set()).add(transition.source)
        for source, target in edges.get(machine.name, ()):
            forward.setdefault(source, set()).add(target)
            backward.setdefault(target, set()).add(source)
        statically = reachable_from(machine.initial, forward)
        reached = {config[number] for config in seen}
        for state in machine.states:
            if state in statically and state not in reached:
                findings.append(
                    Finding(
                        "UNREACHABLE",
                        f"state {state} of {machine.name} is never reached once guards and counters are applied",
                        machine.line,
                        subject=(machine.name, state),
                    )
                )
        goals = {machine.initial} if machine.cyclic else set(machine.terminals)
        finishing = {config for config in seen if config[number] in goals}
        if not finishing:
            continue
        queue = deque(finishing)
        while queue:
            for previous in behind.get(queue.popleft(), ()):
                if previous not in finishing:
                    finishing.add(previous)
                    queue.append(previous)
        statically_finishing = set().union(*(reachable_from(goal, backward) for goal in goals))
        aim = "return to the initial state" if machine.cyclic else "reach a terminal state"
        for state in machine.states:
            stuck = next((c for c in seen if c[number] == state and c not in finishing), None)
            if state in statically_finishing and stuck is not None:
                findings.append(
                    Finding(
                        "TRAP",
                        f"state {state} of {machine.name} cannot {aim} once guards and counters are applied"
                        f" after: {describe_path(stuck)}",
                        machine.line,
                        subject=(machine.name, state),
                        witness=system.witness(stuck),
                    )
                )
    index.system = system
    return findings


def enumerated(module: Module, index: Index) -> System | None:
    """Returns the configurations that the checks enumerated, or enumerates them when no check needed them."""
    if index.system is not None or index.symbolic is not None:
        return index.system
    fresh = Index(module)
    check_system(module, fresh, force=True)
    return fresh.system


def same_request(system: System, move: Move, reference: Move) -> bool:
    """Tells whether a move applies the event of another with the same values, comparing only the values that both clauses read."""
    action, wanted = system.actions[move.action], system.actions[reference.action]
    if (action.machine, action.origin.event) != (wanted.machine, wanted.origin.event):
        return False
    chosen, given = dict(move.chosen), dict(reference.chosen)
    return all(chosen[name] == given[name] for name in chosen.keys() & given.keys())


def outcomes(system: System, config: tuple, reference: Move) -> set[tuple]:
    return {move.successor for move in system.moves.get(config, ()) if same_request(system, move, reference)}


def changed(system: System, before: tuple, after: tuple) -> dict[str, str]:
    return {name: value for name, old, value in zip(system.names, before, after) if old != value and name not in system.hidden}


def race_finding(system: System, config: tuple, first: Move, second: Move) -> Finding | None:
    """Reports two events of different actors that a configuration accepts when their two orders end differently."""
    one, other = system.actions[first.action], system.actions[second.action]
    if not one.origin.actors or not other.origin.actors or set(one.origin.actors) == set(other.origin.actors):
        return None
    after_one = outcomes(system, first.successor, second)
    after_other = outcomes(system, second.successor, first)
    # An event that reads a value which changes freely has several outcomes, so two orders agree when they share one.
    if after_one & after_other:
        return None
    orders = []
    texts = []
    for move, then, ends in ((first, second, after_one), (second, first, after_other)):
        end = min(ends) if ends else None
        outcome = None if end is None else changed(system, config, end)
        orders.append(Order([system.step(move), system.step(then)], outcome))
        if outcome is None:
            result = "refuses the second"
        else:
            result = f"ends with {describe(outcome)}" if outcome else "changes nothing"
        texts.append(f"{system.actions[move.action].label} then {system.actions[then.action].label} {result}")
    where = "at the start" if system.seen[config] is None else f"after: {system.path(config)}"
    witness = Witness(system.assignment(config), system.labels(config), system.route(config), orders)
    return Finding(
        "RACE",
        f"{one.label} and {other.label} can be requested together {where}, and the order changes the outcome: {'; '.join(texts)}",
        one.origin.line,
        subject=(one.machine.split(".")[-1], one.origin.event, other.machine.split(".")[-1], other.origin.event),
        witness=witness,
    )


def check_races(module: Module, index: Index) -> list[Finding]:
    # A race needs two events of the module, so a module whose machines and events are all imported has none.
    if all(module.imported(item.line) for item in (*module.machines, *module.requests)):
        return []
    system = enumerated(module, index)
    if system is None:
        return []
    findings = []
    reported: set[frozenset] = set()
    for config in system.seen:
        moves = system.moves.get(config, [])
        for position, first in enumerate(moves):
            for second in moves[position + 1 :]:
                one, other = system.actions[first.action], system.actions[second.action]
                # A module reports no finding about an event that it imports, as for the other checks of an imported machine.
                if module.imported(one.origin.line) or module.imported(other.origin.line):
                    continue
                names = ((one.machine.split(".")[-1], one.origin.event), (other.machine.split(".")[-1], other.origin.event))
                pair = frozenset(names)
                if len(pair) < 2 or pair in reported:
                    continue
                ordered = (first, second) if names[0] <= names[1] else (second, first)
                finding = race_finding(system, config, *ordered)
                if finding is not None:
                    reported.add(pair)
                    findings.append(finding)
    return findings


def solved_path(route: list[str], state: dict[str, str], rigid: list[str]) -> str:
    path = " -> ".join(route) or "the start"
    return f"{path} with {describe({name: state[name] for name in rigid})}" if rigid else path


def solved_assertions(module: Module, index: Index) -> list[Finding]:
    system = index.symbolic
    findings: list[Finding] = []
    if system is None:
        return findings
    for assertion in module.assertions:
        label = f"assertion {assertion.name}"
        subject = (assertion.name,)
        modal = outer_cans(assertion.formula)
        if modal:
            used = "can" if isinstance(modal[0], Can) else "eventually"
            findings.append(
                Finding("TOO_LARGE", f"{label} uses {used}, which needs the enumerated state space", assertion.line, subject=subject)
            )
            continue
        chosen = closure(index, free_enums(assertion.formula, index) - set(system.states))
        facts = [formula for formula, enums in index.invariant_terms if enums and enums <= chosen]
        wanted = assertion.formula if assertion.mode == "reachable" else Not(assertion.formula)
        answer = system.reach((sorted(chosen - set(system.states)), [*facts, wanted]))
        if answer is True:
            findings.append(Finding("TOO_LARGE", f"the solver could not decide {label}", assertion.line, subject=subject))
        elif assertion.mode == "reachable" and answer is False:
            findings.append(Finding("ASSERTION_FAILED", f"{label} holds in no reachable state", assertion.line, subject=subject))
        elif assertion.mode == "always" and answer:
            route, state = answer
            where = f"after: {solved_path(route, state, module.rigid)}" if route else "at the start"
            findings.append(
                Finding(
                    "ASSERTION_FAILED",
                    f"{label} fails {where} ({describe(state)})",
                    assertion.line,
                    subject=subject,
                    witness=Witness(state, list(route)),
                )
            )
    return findings


def outer_cans(formula: Formula) -> list[Can | Eventually]:
    if isinstance(formula, (Can, Eventually)):
        return [formula]
    if isinstance(formula, Not):
        return outer_cans(formula.operand)
    if isinstance(formula, (And, Or)):
        return [found for operand in formula.operands for found in outer_cans(operand)]
    if isinstance(formula, Implies):
        return outer_cans(formula.premise) + outer_cans(formula.conclusion)
    if isinstance(formula, ForAll):
        return outer_cans(formula.body)
    if isinstance(formula, (Atom, InSet, Exists, Count)):
        return []
    assert_never(formula)


def check_fairness(module: Module, index: Index) -> list[Finding]:
    findings = []
    system = index.system
    for line, machine, event, _ in module.fair:
        copies = [found for found in module.machines if found.name.split(".")[-1] == machine]
        if not copies:
            findings.append(Finding("UNDEFINED", f"machine {machine} of fair is not defined", line, subject=(machine,)))
        elif event not in copies[0].events:
            findings.append(
                Finding("UNDEFINED", f"event {event} of fair is not an event of {machine}", line, subject=(machine, event))
            )
        if system is None:
            continue
        for action in system.actions:
            if action.machine.split(".")[-1] != machine or action.origin.event != event:
                continue
            # The copies of an event for each value of a parameter share one label, so fairness asks for the event with some value.
            free = [name for name in action.free if name not in module.choices]
            if free:
                message = f"fair {machine}.{event} reads {', '.join(free)}, which changes freely, so nothing makes the event happen"
                findings.append(Finding("UNDEFINED", message, line, subject=(machine, event)))
                break
            system.fair.add(action.label)
    return findings


def stalling(system: System, avoid: set[tuple]) -> dict[tuple, str]:
    reasons: dict[tuple, str] = {}
    order: dict[tuple, int] = {}
    low: dict[tuple, int] = {}
    stack: list[tuple] = []
    waiting: set[tuple] = set()

    def inside(config: tuple) -> list[tuple[str, tuple]]:
        return [(label, successor) for label, successor in system.ahead.get(config, ()) if successor in avoid]

    def enter(config: tuple) -> tuple[tuple, Iterator[tuple[str, tuple]]]:
        order[config] = low[config] = len(order)
        stack.append(config)
        waiting.add(config)
        return config, iter(inside(config))

    # Tarjan's algorithm with its own stack, because a path of configurations can be longer than the recursion limit.
    for root in system.seen:
        if root not in avoid or root in order:
            continue
        work = [enter(root)]
        while work:
            config, successors = work[-1]
            unvisited = next((successor for _, successor in successors if successor not in order), None)
            if unvisited is not None:
                work.append(enter(unvisited))
                continue
            work.pop()
            for _, successor in inside(config):
                if successor in waiting:
                    low[config] = min(low[config], low[successor])
            if low[config] != order[config]:
                continue
            component = [stack.pop()]
            while component[-1] != config:
                component.append(stack.pop())
            waiting.difference_update(component)
            members = set(component)
            taken = {label for member in component for label, successor in inside(member) if successor in members}
            enabled = set.intersection(*({label for label, _ in system.ahead.get(member, ())} for member in component))
            # A run that stays in the component is fair unless a fair event is enabled all along and never taken.
            if (system.fair & enabled) - taken:
                continue
            for member in component:
                state = describe(system.assignment(member))
                reasons[member] = f"{', '.join(sorted(taken))} can repeat forever" if taken else f"nothing has to happen in {state}"
    return reasons


def check_assertions(module: Module, index: Index) -> list[Finding]:
    system = index.system
    if not module.assertions:
        return []
    if system is None:
        return solved_assertions(module, index)
    findings: list[Finding] = []
    scopes: dict[int, list[dict[str, str]] | None] = {}
    can_sets: dict[int, set[tuple]] = {}
    stalls: dict[int, tuple[set[tuple], dict[tuple, str]]] = {}

    def scope_of(formula: Formula) -> list[dict[str, str]] | None:
        if id(formula) not in scopes:
            variables = free_enums(formula, index) - system.interesting
            scopes[id(formula)] = worlds(index, variables) if variables else [{}]
        return scopes[id(formula)]

    def ground(formula: Formula, config: tuple) -> Formula:
        if isinstance(formula, Can):
            return And([]) if config in can_set(formula) else Or([])
        if isinstance(formula, Eventually):
            return Or([]) if config in stall_set(formula)[0] else And([])
        if isinstance(formula, Not):
            return Not(ground(formula.operand, config))
        if isinstance(formula, (And, Or)):
            return type(formula)([ground(operand, config) for operand in formula.operands])
        if isinstance(formula, Implies):
            return Implies(ground(formula.premise, config), ground(formula.conclusion, config))
        if isinstance(formula, ForAll):
            return ForAll(formula.variable, formula.enum, ground(formula.body, config))
        if isinstance(formula, (Atom, InSet, Exists, Count)):
            return formula
        assert_never(formula)

    def states_of(formula: Formula, config: tuple) -> list[tuple[dict[str, str], bool]]:
        grounded = ground(formula, config)
        assignment = system.assignment(config)
        return [
            ({**world, **assignment}, evaluate(grounded, {**world, **assignment}, {}, index))
            for world in scope_of(formula) or []
            if agrees(world, assignment)
        ]

    def can_set(formula: Can) -> set[tuple]:
        if id(formula) not in can_sets:
            found = {config for config in system.seen if any(holds for _, holds in states_of(formula.operand, config))}
            queue = deque(found)
            while queue:
                for previous in system.behind.get(queue.popleft(), ()):
                    if previous not in found:
                        found.add(previous)
                        queue.append(previous)
            can_sets[id(formula)] = found
        return can_sets[id(formula)]

    def stall_set(formula: Eventually) -> tuple[set[tuple], dict[tuple, str]]:
        if id(formula) not in stalls:
            # The values that change freely are chosen against the property, so one world that misses it is enough.
            avoid = {config for config in system.seen if not all(holds for _, holds in states_of(formula.operand, config))}
            reasons = stalling(system, avoid)
            doomed = set(reasons)
            queue = deque(doomed)
            while queue:
                for previous in system.behind.get(queue.popleft(), ()):
                    if previous in avoid and previous not in doomed:
                        doomed.add(previous)
                        queue.append(previous)
            stalls[id(formula)] = doomed, reasons
        return stalls[id(formula)]

    def stall(formula: Formula, config: tuple) -> str:
        for found in outer_cans(formula):
            if isinstance(found, Can) or config not in stall_set(found)[0]:
                continue
            doomed, reasons = stall_set(found)
            routes: dict[tuple, list[str]] = {config: []}
            queue = deque([config])
            while queue:
                current = queue.popleft()
                if current in reasons:
                    after = f" after {' -> '.join(routes[current])}" if routes[current] else ""
                    return f", because {reasons[current]}{after}"
                for step, successor in system.ahead.get(current, ()):
                    if successor in doomed and successor not in routes:
                        routes[successor] = [*routes[current], step]
                        queue.append(successor)
        return ""

    def unscoped(formula: Formula) -> bool:
        return scope_of(formula) is None or any(unscoped(inner.operand) for inner in outer_cans(formula))

    for assertion in module.assertions:
        label = f"assertion {assertion.name}"
        subject = (assertion.name,)
        if unscoped(assertion.formula):
            findings.append(
                Finding("TOO_LARGE", f"{label} has too many enum combinations to enumerate", assertion.line, subject=subject)
            )
            continue
        if assertion.mode == "reachable":
            if not any(holds for config in system.seen for _, holds in states_of(assertion.formula, config)):
                findings.append(
                    Finding("ASSERTION_FAILED", f"{label} holds in no reachable state", assertion.line, subject=subject)
                )
            continue
        failure = next(
            (
                (config, state)
                for config in system.seen
                if assertion.mode == "always" or system.seen[config] is None
                for state, holds in states_of(assertion.formula, config)
                if not holds
            ),
            None,
        )
        if failure is not None:
            config, state = failure
            where = "at the start" if system.seen[config] is None else f"after: {system.path(config)}"
            reason = stall(assertion.formula, config)
            findings.append(
                Finding(
                    "ASSERTION_FAILED",
                    f"{label} fails {where} ({describe(state)}){reason}",
                    assertion.line,
                    subject=subject,
                    witness=system.witness(config, state),
                )
            )
    return findings


def check_machines(module: Module, index: Index) -> list[Finding]:
    findings = []
    edges = entering(module.machines, module.requests)
    reported: set[int] = set()
    for machine in module.machines:
        if not module.imported(machine.line):
            findings.extend(check_changes(machine, index, reported))
        if not machine.replica and not module.imported(machine.line):
            findings.extend(check_machine(machine, index, edges.get(machine.name)))
    return findings


def scenario_step(
    machine: Machine, state: str, event: str, world: dict[str, str], index: Index
) -> tuple[str, Transition | None]:
    applicable = [
        t
        for t in machine.transitions
        if t.source == state and t.event == event and all(condition_holds(c, world, index) for c in t.conditions)
    ]
    if applicable:
        return "moved", applicable[0]
    handlings = [
        h
        for h in machine.handlings
        if h.event == event and h.state in (state, "*") and all(condition_holds(c, world, index) for c in h.conditions)
    ]
    # An else clause covers only the cases that no other clause names, so a guarded handling or one of the state comes first.
    handlings.sort(key=lambda h: (not h.conditions, h.state == "*"))
    passed = bool(handlings) and handlings[0].kind in ("ignore", "accept")
    return ("passed" if passed else "refused"), None


def counted(number: int) -> str:
    return "no argument" if number == 0 else "1 argument" if number == 1 else f"{number} arguments"


def run_arguments(
    title: str, owner: str, event: str, parameters: list[Parameter], arguments: list[str], index: Index
) -> tuple[list[str], dict[str, str]]:
    """Returns the problems of the values that a run gives an event and the values of the variables that hold them."""
    if len(arguments) != len(parameters):
        return [f"{title} takes {counted(len(parameters))} but is given {len(arguments)}"], {}
    problems = []
    chosen = {}
    for parameter, value in zip(parameters, arguments):
        variable = chosen_variable(owner, event, parameter.name)
        # A parameter without values already has a finding of its own range.
        definition = index.enums.get(variable)
        if definition is None:
            continue
        if value not in definition.values:
            problems.append(f"{value} is not a value of parameter {parameter.name} of {title}")
        chosen[variable] = value
    return problems, chosen


def apply_effects(transition: Transition, counters: dict[str, int]) -> None:
    for counter, operator, amount in transition.effects:
        if counter in counters:
            counters[counter] = amount if operator == "=" else counters[counter] + amount


def check_joint_scenarios(module: Module, index: Index) -> list[Finding]:
    findings = []
    for scenario in module.joint_scenarios:
        names = {*scenario.start, *scenario.expect, *(machine for machine, _ in scenario.events if machine)}
        unknown = sorted(name for name in names if name not in index.machines)
        if unknown:
            findings.append(
                Finding(
                    "UNDEFINED",
                    f"scenario {scenario.name} names {', '.join(unknown)}, which is not a machine",
                    scenario.line,
                    subject=(scenario.name, *unknown),
                )
            )
            continue
        problems = []
        for machine_name, state in (*scenario.start.items(), *scenario.expect.items()):
            if state not in index.machines[machine_name].states:
                problems.append(f"{state} is not a state of {machine_name}")
        choices: list[dict[str, str]] = []
        for position, (machine_name, event) in enumerate(scenario.events):
            if machine_name and event not in index.machines[machine_name].events:
                problems.append(f"{event} is not an event of {machine_name}")
                continue
            owner = index.machines[machine_name] if machine_name else index.requests[event]
            parameters = owner.parameters.get(event, []) if isinstance(owner, Machine) else owner.parameters
            title = f"{machine_name}.{event}" if machine_name else event
            given = scenario.arguments[position] if position < len(scenario.arguments) else []
            found, chosen = run_arguments(title, machine_name.rpartition(".")[2], event, parameters, given, index)
            problems += found
            choices.append(chosen)
        missing = [name for name in index.machines if name in names and name not in scenario.start]
        problems += [f"{name} has no start state" for name in missing]
        if problems:
            findings.append(
                Finding("UNDEFINED", f"scenario {scenario.name}: {'; '.join(problems)}", scenario.line, subject=(scenario.name,))
            )
            continue
        states = dict(scenario.start)
        counters = {counter: 0 for name in states for counter in index.machines[name].counters}
        fields = dict(index.starts)
        failed = False
        for (machine_name, event), chosen in zip(scenario.events, choices):
            if machine_name:
                machine = index.machines[machine_name]
            else:
                request = index.requests[event]
                machine = Machine(request.line, event, transitions=request.transitions, handlings=request.handlings)
            world = {**fields, **states, **{counter: str(value) for counter, value in counters.items()}, **chosen}
            outcome, transition = scenario_step(machine, states.get(machine_name, ""), event, world, index)
            if transition is not None:
                for name, value in transition.updates:
                    (states if name in states else fields)[name] = value
                if machine_name:
                    states[machine_name] = transition.target
                apply_effects(transition, counters)
            elif outcome != "passed":
                refused = f"{machine_name}.{event} is not accepted in {states[machine_name]}" if machine_name else f"{event} is not accepted"
                findings.append(
                    Finding(
                        "SCENARIO_FAILED",
                        f"scenario {scenario.name}: {refused} ({describe(world)})",
                        scenario.line,
                        subject=(scenario.name, machine_name, event) if machine_name else (scenario.name, event),
                        witness=Witness(world, []),
                    )
                )
                failed = True
                break
        if not failed:
            differing = [f"{name} is {states[name]} instead of {state}" for name, state in scenario.expect.items() if states[name] != state]
            if differing:
                findings.append(
                    Finding(
                        "SCENARIO_FAILED",
                        f"scenario {scenario.name} ends with {'; '.join(differing)}",
                        scenario.line,
                        subject=(scenario.name,),
                    )
                )
    return findings


def check_scenarios(module: Module, index: Index) -> list[Finding]:
    findings = []
    for scenario in module.scenarios:
        machine = index.machines.get(scenario.machine)
        if machine is None:
            findings.append(
                Finding(
                    "UNDEFINED", f"machine {scenario.machine} is not defined", scenario.line, subject=(scenario.name, scenario.machine)
                )
            )
            continue
        undefined = [f"{state} is not a state of {machine.name}" for state in (scenario.start, scenario.expect) if state not in machine.states]
        undefined += [f"{event} is not an event of {machine.name}" for event in scenario.events if event not in machine.events]
        choices: list[dict[str, str]] = []
        for position, event in enumerate(scenario.events):
            given = scenario.arguments[position] if position < len(scenario.arguments) else []
            found, chosen = run_arguments(event, machine.name.rpartition(".")[2], event, machine.parameters.get(event, []), given, index)
            undefined += found
            choices.append(chosen)
        if undefined:
            findings.append(
                Finding("UNDEFINED", f"scenario {scenario.name}: {'; '.join(undefined)}", scenario.line, subject=(scenario.name,))
            )
            continue
        problems = [
            finding
            for condition in scenario.given
            for finding in check_condition(condition, index, scenario.line, (scenario.name,))
        ]
        if problems:
            findings.extend(problems)
            continue
        names = sorted(guard_enums(scenario.given, index))
        domains = [index.enums[name].values for name in names]
        size = 1
        for domain in domains:
            size *= len(domain)
        if size > ENUMERATION_LIMIT:
            findings.append(
                Finding(
                    "TOO_LARGE",
                    f"scenario {scenario.name} has too many given combinations to enumerate",
                    scenario.line,
                    subject=(scenario.name,),
                )
            )
            continue
        givens = [
            given
            for given in (dict(zip(names, values)) for values in product(*domains))
            if all(evaluate(condition, given, {}, index) for condition in scenario.given)
        ]
        if not givens:
            findings.append(
                Finding(
                    "SCENARIO_FAILED",
                    f"scenario {scenario.name} is given values that no combination satisfies",
                    scenario.line,
                    subject=(scenario.name,),
                )
            )
        for given in givens:
            failure = replay(machine, scenario, given, index, choices)
            if failure:
                where = f" when {describe(given)}" if len(givens) > 1 else ""
                findings.append(
                    Finding(
                        "SCENARIO_FAILED",
                        f"scenario {scenario.name}{failure}{where}",
                        scenario.line,
                        subject=(scenario.name,),
                        witness=Witness(given, []) if len(givens) > 1 else None,
                    )
                )
                break
    return findings


def replay(machine: Machine, scenario: Scenario, given: dict[str, str], index: Index, choices: list[dict[str, str]]) -> str:
    counters = {counter: 0 for counter in machine.counters}
    fields = {**index.starts, **given}
    state = scenario.start
    for event, chosen in zip(scenario.events, choices):
        world = {**fields, **{counter: str(value) for counter, value in counters.items()}, **chosen}
        outcome, transition = scenario_step(machine, state, event, world, index)
        if transition is not None:
            state = transition.target
            apply_effects(transition, counters)
            fields.update(transition.updates)
        elif outcome != "passed":
            return f": {event} is not accepted in {state}"
    return "" if state == scenario.expect else f" ends in {state} instead of {scenario.expect}"


def term_type(term: Term, index: Index, line: int, findings: list[Finding], owner: tuple[str, ...]) -> str | None:
    if isinstance(term, Reference):
        entity = index.entities.get(term.entity)
        if entity is None:
            findings.append(Finding("UNDEFINED", f"entity {term.entity} is not defined", line, subject=(*owner, term.entity)))
            return None
        types = dict(entity.fields)
        if term.attribute not in types:
            findings.append(
                Finding(
                    "UNDEFINED",
                    f"{term.entity}.{term.attribute} is not a field",
                    line,
                    subject=(*owner, term.entity, term.attribute),
                )
            )
            return None
        return base_type(types[term.attribute])
    argument_type = term_type(term.argument, index, line, findings, owner)
    if argument_type is None:
        return None
    if term.function in ("next", "before"):
        if argument_type not in TIME_TYPES:
            findings.append(
                Finding(
                    "UNIT_MISMATCH",
                    f"{term.function} needs a time value but got {argument_type}",
                    line,
                    subject=(*owner, term.function),
                )
            )
            return None
        return argument_type
    if term.function == "month_of":
        if argument_type != "Day":
            findings.append(
                Finding("UNIT_MISMATCH", f"month_of needs a Day but got {argument_type}", line, subject=(*owner, term.function))
            )
            return None
        return "Month"
    findings.append(Finding("UNDEFINED", f"function {term.function} is not defined", line, subject=(*owner, term.function)))
    return None


def check_laws(module: Module, index: Index) -> list[Finding]:
    findings: list[Finding] = []
    for law in module.laws:
        left = term_type(law.left, index, law.line, findings, (law.identifier,))
        right = term_type(law.right, index, law.line, findings, (law.identifier,))
        if left is not None and right is not None and left != right:
            findings.append(
                Finding("UNIT_MISMATCH", f"law {law.identifier} compares {left} with {right}", law.line, subject=(law.identifier,))
            )
    if module.laws and not findings:
        try:
            clashing = conflicting_laws(module.laws)
        except Undecided:
            return [
                Finding(
                    "TOO_LARGE",
                    "the solver could not decide whether the laws hold together",
                    module.laws[0].line,
                    subject=tuple(law.identifier for law in module.laws),
                )
            ]
        if clashing:
            names = ", ".join(law.identifier for law in clashing)
            findings.append(
                Finding(
                    "CONTRADICTION",
                    f"the laws {names} cannot hold together",
                    clashing[0].line,
                    subject=tuple(law.identifier for law in clashing),
                )
            )
    return findings


def check_unknowns(module: Module, index: Index) -> list[Finding]:
    findings = []
    for owner, subject, line, assumes in statement_assumptions(module):
        findings.extend(check_assumptions(assumes, index, line, owner, subject))
    referenced = referenced_unknowns(module)
    for unknown in module.unknowns:
        attributes = unknown.attributes
        subject = (unknown.identifier,)
        imported = module.locate(unknown.line)[0] is not None
        if imported and unknown.identifier not in referenced:
            continue
        title = unknown.identifier + (f" ({attributes['label']})" if "label" in attributes else "")
        if "source" not in attributes:
            findings.append(Finding("MISSING_SOURCE", f"unknown {unknown.identifier} has no source", unknown.line, subject=subject))
        if unknown.policy == "structure":
            findings.append(Finding("UNKNOWN_STRUCTURE", f"the structure {title} is undecided", unknown.line, subject=subject))
        elif unknown.policy == "value":
            if "provisional" not in attributes:
                findings.append(
                    Finding("UNKNOWN_VALUE", f"unknown {unknown.identifier} has no provisional decision", unknown.line, subject=subject)
                )
            elif unverified(unknown):
                findings.append(
                    Finding(
                        "UNVERIFIED",
                        f"{unknown.identifier} is provisional and unverified",
                        unknown.line,
                        blocking=False,
                        subject=subject,
                    )
                )
    return findings
