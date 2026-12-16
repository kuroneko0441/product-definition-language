"""Deterministic sentences for rules, built from labels and Korean particle rules."""

from copy import copy
from typing import assert_never

from .ground import NONE, chosen_variable
from .model import And, Atom, Can, Count, Eventually, Exists, ForAll, Formula, Implies, InSet, Module, Not, Or, Parameter, Rule, is_number

HANGUL_FIRST = 0xAC00
HANGUL_LAST = 0xD7A3
FINAL_CONSONANT_SLOTS = 28
# Digits whose Korean reading ends in a consonant: 영, 일, 삼, 육, 칠, 팔, and the 십, 백, 천, 만 that a trailing 0 reads as.
DIGITS_WITH_FINAL_CONSONANT = set("013678")
# Capital letters whose Korean reading ends in a consonant: 엘, 엠, 엔, 알.
LETTERS_WITH_FINAL_CONSONANT = set("LMNR")
CLOSING_MARKS = " '\"`"
# The Korean wording of none, which a comparison leaves unquoted so that it reads apart from a quoted value of an enum labeled the same.
NO_VALUE = "없음"


class Names:
    def __init__(self, module: Module, language: str):
        self.labels: dict[str, str] = {}
        self.field_types = {(e.name, n): t for e in module.entities for n, t in e.fields}
        self.field_labels: dict[tuple[str, str], str] = {}
        self.constants = {constant.name for constant in module.constants}
        self.entities = {entity.name for entity in module.entities}
        self.chosen: dict[str, str] = {}
        # The entity or enum of each name that a path or a value may start with, such as this or the variable of a quantifier.
        self.bound: dict[str, str] = {}
        self.korean = language == "ko"
        self.event_labels: dict[tuple[str, str], str] = {}
        # Every event as its machine and its name, with an empty machine for an event without a machine.
        self.events = [(machine.name, event) for machine in module.machines for event in machine.events]
        self.events += [("", request.name) for request in module.requests]
        self.parameter_types = {
            chosen_variable(machine.name, event, parameter.name): parameter.type.removesuffix("?")
            for machine in module.machines
            for event, parameters in machine.parameters.items()
            for parameter in parameters
        }
        self.parameter_types.update(
            {
                chosen_variable("", request.name, parameter.name): parameter.type.removesuffix("?")
                for request in module.requests
                for parameter in request.parameters
            }
        )
        if language != "ko":
            self.value_labels: dict[tuple[str, str], str] = {}
            return
        for entity in module.entities:
            for field_name, field_label in entity.field_labels.items():
                self.field_labels[(entity.name, field_name)] = field_label
        for entity in reversed(module.entities):
            if entity.label:
                self.labels[entity.name] = entity.label
        for declaration in module.declarations:
            if declaration.label:
                self.labels[declaration.name] = declaration.label
        for enum in module.enums:
            if enum.label:
                self.labels[enum.name] = enum.label
        for term in module.terms:
            if term.label:
                self.labels[term.name] = term.label
        for constant in module.constants:
            if constant.label:
                self.labels[constant.name] = constant.label
        for derivation in module.derivations:
            if derivation.label:
                self.labels[derivation.name] = derivation.label
        for screen in module.screens:
            if screen.label:
                self.labels[screen.name] = screen.label
        for request in module.requests:
            if request.label:
                self.labels[request.name] = request.label
                self.event_labels[("", request.name)] = request.label
        self.value_labels = {
            (enum.name, value): label
            for enum in module.enums
            for value, label in enum.value_labels.items()
        }
        for machine in module.machines:
            if machine.label:
                self.labels[machine.name] = machine.label
            for counter, counter_label in machine.counter_labels.items():
                self.labels[counter] = counter_label
            for state, state_label in machine.state_labels.items():
                self.value_labels[(machine.name, state)] = state_label
            for event, event_label in machine.event_labels.items():
                self.event_labels[(machine.name, event)] = event_label

    def show(self, name: str) -> str:
        walked = self.walk(name) if "." in name else None
        if walked:
            return "의 ".join(walked[0])
        return self.labels.get(name) or name

    def field(self, entity: str, attribute: str) -> str:
        label = self.field_labels.get((entity, attribute))
        type_name = self.field_types.get((entity, attribute), attribute).removesuffix("?").removeprefix("list ")
        return label or self.show(type_name)

    def event(self, machine: str, event: str) -> str:
        return self.event_labels.get((machine, event)) or event

    def shared(self, wording: str) -> bool:
        """Tells whether several events read as the same wording, so that a sentence has to name their machines."""
        return sum(1 for machine, event in self.events if self.event(machine, event) == wording) > 1

    def within(self, bound: dict[str, str]) -> "Names":
        """Returns a copy that reads each name of bound, such as this, as an instance or a value of the set that it maps to."""
        scoped = copy(self)
        scoped.bound = {**self.bound, **{name: kind for name, kind in bound.items() if kind}}
        return scoped

    def walk(self, path: str) -> tuple[list[str], str] | None:
        """Returns the wording of each step of a path that starts with a bound name, and the type or machine that the path ends at."""
        head, *members = path.split(".")
        if not self.korean or head not in self.bound:
            return None
        kind = self.bound[head]
        parts = [] if head == "this" else [self.chosen.get(head, head)]
        for member in members:
            if (kind, member) in self.field_types:
                field_type = self.field_types[(kind, member)].removesuffix("?").removeprefix("list ")
                parts.append(self.field_labels.get((kind, member)) or self.labels.get(field_type) or member)
                kind = field_type
            else:
                parts.append(self.show(member))
                kind = member
        return parts, kind

    def refers(self, value: str) -> bool:
        """Tells whether a value names an instance through a bound name rather than a value of an enum."""
        return value.split(".")[0] in self.bound

    def value(self, variable: str, value: str) -> str:
        if value in self.chosen:
            return self.chosen[value]
        if value == NONE and self.korean:
            return NO_VALUE
        if value == "this" and "this" in self.bound:
            return f"이 {self.show(self.bound['this'])}"
        if self.refers(value):
            return self.show(value)
        walked = self.walk(variable) if "." in variable else None
        kind = walked[1] if walked else self.bound.get(variable, variable)
        return self.value_labels.get((kind, value)) or (self.show(value) if value in self.constants else value)

    def choosing(self, parameters: list[Parameter], prefix: str) -> "Names":
        """Returns a copy that names each parameter of an event by the prefix and the label of the set that it ranges over."""
        if not parameters:
            return self
        chosen = copy(self)
        chosen.labels = dict(self.labels)
        chosen.value_labels = dict(self.value_labels)
        chosen.chosen = dict(self.chosen)
        chosen.bound = dict(self.bound)
        for parameter in parameters:
            base = parameter.type.removesuffix("?")
            wording = f"{prefix} {self.show(base)}"
            chosen.labels[parameter.name] = wording
            chosen.chosen[parameter.name] = wording
            if base in self.entities:
                chosen.bound[parameter.name] = base
            labels = {(parameter.name, value): label for (owner, value), label in self.value_labels.items() if owner == base}
            chosen.value_labels.update(labels)
        return chosen


def has_final_consonant(text: str) -> bool:
    """Tells whether a text ends in a consonant as Korean reads it, reading digits and capital letters by their names and skipping a closing parenthetical."""
    text = text.rstrip(CLOSING_MARKS)
    if text.endswith(")") and "(" in text:
        return has_final_consonant(text[: text.rindex("(")])
    if not text:
        return False
    last = text[-1]
    code = ord(last)
    if HANGUL_FIRST <= code <= HANGUL_LAST:
        return (code - HANGUL_FIRST) % FINAL_CONSONANT_SLOTS != 0
    return last in DIGITS_WITH_FINAL_CONSONANT or last in LETTERS_WITH_FINAL_CONSONANT


def attach(text: str, with_consonant: str, without_consonant: str) -> str:
    return text + (with_consonant if has_final_consonant(text) else without_consonant)


PRECEDENCE = {Implies: 1, Or: 2, And: 3}
SYMBOLS = {"!=": "≠", "<=": "≤", ">=": "≥"}
KOREAN_ORDERINGS = {
    "<": ("보다 작을 때", "보다 작고"),
    "<=": (" 이하일 때", " 이하이고"),
    ">": ("보다 클 때", "보다 크고"),
    ">=": (" 이상일 때", " 이상이고"),
}
ENGLISH_ORDERINGS = {"<": "less than", "<=": "at most", ">": "greater than", ">=": "at least"}
KOREAN_SHORT_ORDERINGS = {"<": "보다 작음", "<=": " 이하", ">": "보다 큼", ">=": " 이상"}
OPPOSITES = {"=": "!=", "!=": "=", "<": ">=", "<=": ">", ">": "<=", ">=": "<"}


def formula_text(formula: Formula, parent: int = 0) -> str:
    if isinstance(formula, Atom):
        return f"{formula.left} {SYMBOLS.get(formula.operator, formula.operator)} {formula.right}"
    if isinstance(formula, InSet):
        return f"{formula.left} ∈ {{{', '.join(formula.values)}}}"
    if isinstance(formula, Not):
        return f"¬({formula_text(formula.operand)})"
    if isinstance(formula, (Can, Eventually)):
        return f"{'can' if isinstance(formula, Can) else 'eventually'} ({formula_text(formula.operand)})"
    if isinstance(formula, (ForAll, Exists)):
        symbol = "∀" if isinstance(formula, ForAll) else "∃"
        text = f"{symbol} {formula.variable} ∈ {formula.enum} : {formula_text(formula.body)}"
        return f"({text})" if parent else text
    if isinstance(formula, Count):
        operator = SYMBOLS.get(formula.operator, formula.operator)
        return f"count({formula.variable} ∈ {formula.enum} : {formula_text(formula.body)}) {operator} {formula.bound}"
    level = PRECEDENCE[type(formula)]
    if isinstance(formula, Implies):
        text = f"{formula_text(formula.premise, level + 1)} ⇒ {formula_text(formula.conclusion, level)}"
    elif isinstance(formula, (And, Or)):
        joiner = " ∧ " if isinstance(formula, And) else " ∨ "
        text = joiner.join(formula_text(operand, level + 1) for operand in formula.operands)
    else:
        assert_never(formula)
    return f"({text})" if parent > level else text


def operand(names: Names, left: str, right: str) -> str:
    """Names the right side of a comparison, quoting a value of an enum and leaving an instance, a number, or a constant bare."""
    shown = names.value(left, right)
    if is_number(right) or right in names.constants or right in ("this", NONE) or names.refers(right):
        return shown
    return f"'{shown}'"


def labeled_formula(formula: Formula, names: Names, parent: int = 0) -> str:
    """Writes a formula with its symbols and with the labels of the names that it reads."""
    if isinstance(formula, Atom):
        return f"{names.show(formula.left)} {SYMBOLS.get(formula.operator, formula.operator)} {operand(names, formula.left, formula.right)}"
    if isinstance(formula, InSet):
        return f"{names.show(formula.left)} ∈ {{{', '.join(operand(names, formula.left, v) for v in formula.values)}}}"
    if isinstance(formula, Not):
        return f"¬({labeled_formula(formula.operand, names)})"
    if isinstance(formula, (Can, Eventually)):
        return f"{'can' if isinstance(formula, Can) else 'eventually'} ({labeled_formula(formula.operand, names)})"
    if isinstance(formula, (ForAll, Exists, Count)):
        inner = names.within({formula.variable: formula.enum})
        each = f"{formula.variable} ∈ {names.show(formula.enum)} : {labeled_formula(formula.body, inner)}"
        if isinstance(formula, Count):
            return f"count({each}) {SYMBOLS.get(formula.operator, formula.operator)} {names.value('', formula.bound)}"
        text = f"{'∀' if isinstance(formula, ForAll) else '∃'} {each}"
        return f"({text})" if parent else text
    level = PRECEDENCE[type(formula)]
    if isinstance(formula, Implies):
        text = f"{labeled_formula(formula.premise, names, level + 1)} ⇒ {labeled_formula(formula.conclusion, names, level)}"
    elif isinstance(formula, (And, Or)):
        joiner = " ∧ " if isinstance(formula, And) else " ∨ "
        text = joiner.join(labeled_formula(operand, names, level + 1) for operand in formula.operands)
    else:
        assert_never(formula)
    return f"({text})" if parent > level else text


def flattened(conditions: list[Formula]) -> list[Formula]:
    """Splits the conjunctions of a list of conditions and turns a negated comparison into the opposite comparison."""
    result: list[Formula] = []
    for condition in conditions:
        if isinstance(condition, And):
            result += flattened(condition.operands)
        elif isinstance(condition, Not) and isinstance(condition.operand, Atom) and condition.operand.operator in ("=", "!="):
            atom = condition.operand
            result.append(Atom(atom.left, "!=" if atom.operator == "=" else "=", atom.right))
        else:
            result.append(condition)
    return result


def compared(condition: Formula) -> tuple[Atom | InSet, bool] | None:
    """Returns a condition that compares one name with values and whether it is negated, turning a negated comparison into the opposite one, or None for any other formula."""
    negated = isinstance(condition, Not)
    inner = condition.operand if isinstance(condition, Not) else condition
    if isinstance(inner, Atom):
        return (Atom(inner.left, OPPOSITES[inner.operator], inner.right) if negated else inner), False
    if isinstance(inner, InSet):
        return inner, negated
    return None


def required_value(inner: Atom | InSet, negated: bool, names: Names) -> str:
    """Words the value that a comparison requires of its name, without the name."""
    if isinstance(inner, InSet):
        if not names.korean:
            return f"{'∉' if negated else '∈'} {{{', '.join(operand(names, inner.left, v) for v in inner.values)}}}"
        options = " 또는 ".join(operand(names, inner.left, value) for value in inner.values)
        return options + (" 아님" if negated else "")
    value = operand(names, inner.left, inner.right)
    if not names.korean:
        return f"{SYMBOLS.get(inner.operator, inner.operator)} {value}"
    if inner.right == NONE and inner.operator in ("=", "!="):
        return NO_VALUE if inner.operator == "=" else "있음"
    quoted = value.startswith("'")
    if inner.operator == "=":
        return value if quoted else f"{attach(value, '과', '와')} 같음"
    if inner.operator == "!=":
        return f"{value} 아님" if quoted else f"{attach(value, '과', '와')} 같지 않음"
    return f"{value}{KOREAN_SHORT_ORDERINGS[inner.operator]}"


def short_condition(condition: Formula, names: Names) -> str | None:
    """Words a comparison as the name and the value that it requires, or returns None for any other formula."""
    shown = compared(condition)
    if shown is None:
        return None
    inner, negated = shown
    if not names.korean:
        return labeled_formula(Not(inner) if negated else inner, names)
    return f"{names.show(inner.left)} {required_value(inner, negated, names)}"


def korean_phrase(condition: Formula, names: Names, last: bool) -> str:
    """Words one condition, ending it to close the clause when it is the last one and to join the next one otherwise."""
    negated = isinstance(condition, Not) and isinstance(condition.operand, InSet)
    inner = condition.operand if isinstance(condition, Not) else condition
    if isinstance(inner, InSet):
        subject = attach(names.show(inner.left), "이", "가")
        options = " 또는 ".join(operand(names, inner.left, v) for v in inner.values)
        if negated:
            return f"{subject} {attach(options, '이', '가')}" + (" 아닐 때" if last else " 아니고")
        return f"{subject} {options}" + ("일 때" if last else "이고")
    if isinstance(condition, Atom) and condition.right == NONE and condition.operator in ("=", "!="):
        subject = attach(names.show(condition.left), "이", "가")
        held = "없" if condition.operator == "=" else "있"
        return f"{subject} {held}" + ("을 때" if last else "고")
    if isinstance(condition, Atom) and (condition.operator in ("=", "!=") or "." not in condition.right):
        subject = attach(names.show(condition.left), "이", "가")
        shown = operand(names, condition.left, condition.right)
        if condition.operator == "!=":
            return f"{subject} {attach(shown, '이', '가')}" + (" 아닐 때" if last else " 아니고")
        if condition.operator == "=":
            return f"{subject} {shown}" + ("일 때" if last else "이고")
        closing, joining = KOREAN_ORDERINGS[condition.operator]
        return f"{subject} {shown}" + (closing if last else joining)
    return f"`{labeled_formula(condition, names)}` 조건이 " + ("성립할 때" if last else "성립하고")


def korean_condition(conditions: list[Formula], names: Names) -> str:
    conditions = flattened(conditions)
    return " ".join(korean_phrase(condition, names, position == len(conditions) - 1) for position, condition in enumerate(conditions))


def english_condition(conditions: list[Formula], names: Names) -> str:
    parts = []
    for condition in conditions:
        if isinstance(condition, InSet):
            parts.append(f"{names.show(condition.left)} is one of {', '.join(condition.values)}")
        elif isinstance(condition, Atom) and condition.operator == "!=":
            parts.append(f"{names.show(condition.left)} is not {condition.right}")
        elif isinstance(condition, Atom) and condition.operator == "=":
            parts.append(f"{names.show(condition.left)} is {names.value(condition.left, condition.right)}")
        elif isinstance(condition, Atom) and "." not in condition.left + condition.right:
            relation = ENGLISH_ORDERINGS[condition.operator]
            parts.append(f"{names.show(condition.left)} is {relation} {names.value(condition.left, condition.right)}")
        else:
            parts.append(f"`{formula_text(condition)}` holds")
    return " and ".join(parts)


def korean_sentence(rule: Rule, names: Names) -> str:
    permit = rule.effect == "permit"
    names = names.within({"this": rule.resource if rule.resource in names.entities else ""})
    if rule.actor == "*":
        subject = "누구나" if permit else "누구도"
    else:
        subject = attach(names.show(rule.actor), "은", "는")
    resource = "모든 대상" if rule.resource == "*" else names.show(rule.resource)
    ending = "할 수 있다." if permit else "할 수 없다."
    if rule.action == "*":
        predicate = f"{resource}에 대한 모든 동작을 {ending}"
    else:
        # An action labeled after its resource, such as "세션 생성" on "세션", reads the resource once.
        action = names.show(rule.action).removeprefix(f"{resource} ")
        predicate = f"{attach(resource, '을', '를')} {action}{ending}"
    clause = korean_condition(rule.conditions, names) + ", " if rule.conditions else ""
    sentence = f"{clause}{subject} {predicate}"
    if permit and rule.requires:
        sentence += f" 이때 {attach(names.show(rule.requires), '을', '를')} 입력해야 한다."
    return sentence


def english_sentence(rule: Rule, names: Names) -> str:
    permit = rule.effect == "permit"
    subject = "Anyone" if rule.actor == "*" else names.show(rule.actor)
    modal = "may" if permit else "may not"
    resource = "any resource" if rule.resource == "*" else names.show(rule.resource)
    action = "do anything with" if rule.action == "*" else names.show(rule.action)
    clause = f"When {english_condition(rule.conditions, names)}, " if rule.conditions else ""
    sentence = f"{clause}{subject.lower() if clause and rule.actor == '*' else subject} {modal} {action} {resource}."
    if permit and rule.requires:
        sentence += f" A {names.show(rule.requires)} is required."
    return sentence


def sentence(rule: Rule, names: Names, language: str) -> str:
    return korean_sentence(rule, names) if language == "ko" else english_sentence(rule, names)
