"""Syntax tree for the product definition language."""

from dataclasses import dataclass, field
from pathlib import Path
from typing import Union

TIME_ACTOR = "time"


def is_number(text: str) -> bool:
    return text.isascii() and text.isdigit()


@dataclass
class EnumDefinition:
    line: int
    name: str
    values: list[str]
    why: str = ""
    label: str = ""
    value_labels: dict[str, str] = field(default_factory=dict)
    stored: dict[str, str] = field(default_factory=dict)


@dataclass
class EntityDefinition:
    line: int
    name: str
    key: list[str]
    passive: bool
    fields: list[tuple[str, str]]
    why: str = ""
    label: str = ""
    field_notes: dict[str, str] = field(default_factory=dict)
    field_labels: dict[str, str] = field(default_factory=dict)
    fixed: list[str] = field(default_factory=list)
    starts: dict[str, str] = field(default_factory=dict)


@dataclass
class TermDefinition:
    line: int
    name: str
    why: str = ""
    label: str = ""


@dataclass
class Derivation:
    line: int
    name: str
    entity: str
    source: str
    mixed: str
    label: str = ""
    mixed_label: str = ""
    why: str = ""
    assumes: list[str] = field(default_factory=list)
    type: str = ""
    sources: list[str] = field(default_factory=list)


@dataclass
class Screen:
    line: int
    name: str
    entity: str
    shows: list[str]
    label: str = ""
    why: str = ""
    assumes: list[str] = field(default_factory=list)
    actors: list[str] = field(default_factory=list)


@dataclass
class Link:
    line: int
    kind: str
    path: str
    note: str = ""


@dataclass
class DesignScreen:
    line: int
    name: str
    links: list[Link] = field(default_factory=list)
    assumes: list[str] = field(default_factory=list)
    label: str = ""
    note: str = ""


@dataclass
class Design:
    name: str
    label: str = ""
    screens: list[DesignScreen] = field(default_factory=list)


@dataclass
class Declaration:
    line: int
    kind: str
    name: str
    label: str = ""
    why: str = ""
    performed_by: list[str] = field(default_factory=list)
    applies_to: list[str] = field(default_factory=list)
    grants: list[str] = field(default_factory=list)


@dataclass
class Rule:
    line: int
    effect: str
    actor: str
    action: str
    resource: str
    conditions: list["Formula"]
    requires: str = ""
    why: str = ""
    assumes: list[str] = field(default_factory=list)
    # Where the rule comes from, such as a meeting record, which the text block gives as source.
    citation: str = ""


@dataclass
class Change:
    """A change that a clause applies to every instance of an entity for which its condition holds."""

    variable: str
    entity: str
    path: str
    # A literal value, a parameter of the event, or the path of a field whose value the change copies.
    value: str
    condition: "Formula | None" = None
    # The further variables that the change binds with their entities, which its condition and its copied value read.
    others: list[tuple[str, str]] = field(default_factory=list)
    # The line of the reaction clause that adds the change to an imported event, or 0 for a change of the clause itself.
    line: int = 0


@dataclass
class Parameter:
    """A value that the actor of an event chooses, from an enum or from the instances of a scoped entity."""

    line: int
    name: str
    type: str


@dataclass
class Transition:
    line: int
    # A clause of an event without a machine has no state, so its source and target are empty.
    source: str
    target: str
    event: str
    actors: list[str] = field(default_factory=list)
    why: str = ""
    assumes: list[str] = field(default_factory=list)
    conditions: list["Formula"] = field(default_factory=list)
    effects: list[tuple[str, str, int]] = field(default_factory=list)
    after: str = ""
    updates: list[tuple[str, str]] = field(default_factory=list)
    changes: list[Change] = field(default_factory=list)
    # A clause that names no next state of its own machine stays, unless one of its changes reaches its own copy.
    stays: bool = False
    # Expansion splits a clause with undecided conditional changes into copies that share its line and differ in this number.
    variant: int = 0
    citation: str = ""
    # The imported events without a machine that the clause applies in its step.
    applies: list[str] = field(default_factory=list)
    # The lines of the reactions whose changes the clause of an imported event takes in its step.
    reacted: tuple[int, ...] = ()

    @property
    def actor(self) -> str:
        return ", ".join(self.actors)


@dataclass
class Handling:
    line: int
    kind: str
    state: str
    event: str
    why: str = ""
    assumes: list[str] = field(default_factory=list)
    conditions: list["Formula"] = field(default_factory=list)
    actors: list[str] = field(default_factory=list)
    # Expansion copies a guarded clause that reads a parameter once for each value, and the copies differ in this number.
    variant: int = 0
    citation: str = ""


@dataclass
class Request:
    """An event that belongs to no machine, so its clauses change other machines and fields or nothing."""

    line: int
    name: str
    transitions: list[Transition] = field(default_factory=list)
    handlings: list[Handling] = field(default_factory=list)
    label: str = ""
    why: str = ""
    parameters: list[Parameter] = field(default_factory=list)
    citation: str = ""
    # Expansion copies each clause that takes the changes of a reaction once more without them, which the grouping of imported states reads.
    shadows: list[Transition] = field(default_factory=list)


@dataclass
class Reaction:
    """Changes that a module adds to the step of an event that it imports."""

    line: int
    # The machine of the event, or an empty string for an event without a machine.
    machine: str
    event: str
    # Each clause holds its guard as conditions and its changes, and it names no state, actor, or else outcome.
    clauses: list[Transition] = field(default_factory=list)

    @property
    def title(self) -> str:
        return f"{self.machine}.{self.event}" if self.machine else self.event


@dataclass
class Refusal:
    """A case in which a clause applies an imported event that refuses, so the step of the clause cannot happen."""

    line: int
    machine: str
    event: str
    applied: str
    transition: Transition


@dataclass
class Machine:
    line: int
    name: str
    states: list[str] = field(default_factory=list)
    initial: str = ""
    terminals: list[str] = field(default_factory=list)
    events: list[str] = field(default_factory=list)
    transitions: list[Transition] = field(default_factory=list)
    handlings: list[Handling] = field(default_factory=list)
    label: str = ""
    state_labels: dict[str, str] = field(default_factory=dict)
    event_labels: dict[str, str] = field(default_factory=dict)
    cyclic: bool = False
    why: str = ""
    counters: dict[str, int] = field(default_factory=dict)
    counter_labels: dict[str, str] = field(default_factory=dict)
    entity: str = ""
    replica: bool = False
    counter_bounds: dict[str, str] = field(default_factory=dict)
    event_notes: dict[str, str] = field(default_factory=dict)
    state_stored: dict[str, str] = field(default_factory=dict)
    parameters: dict[str, list[Parameter]] = field(default_factory=dict)
    event_citations: dict[str, str] = field(default_factory=dict)
    # Expansion copies each clause that takes the changes of a reaction once more without them, which the grouping of imported states reads.
    shadows: list[Transition] = field(default_factory=list)


@dataclass
class Scenario:
    line: int
    name: str
    machine: str
    start: str
    events: list[str]
    expect: str
    given: list["Formula"] = field(default_factory=list)
    # The values given to the parameters of each event, in the order of the events.
    arguments: list[list[str]] = field(default_factory=list)


@dataclass
class JointScenario:
    line: int
    name: str
    start: dict[str, str]
    events: list[tuple[str, str]]
    expect: dict[str, str]
    arguments: list[list[str]] = field(default_factory=list)


@dataclass
class Unknown:
    line: int
    policy: str
    identifier: str
    attributes: dict[str, str]


@dataclass
class Reference:
    entity: str
    attribute: str


@dataclass
class Call:
    function: str
    argument: "Term"


Term = Union[Reference, Call]


@dataclass
class Law:
    line: int
    identifier: str
    left: Term
    operator: str
    right: Term
    why: str = ""
    assumes: list[str] = field(default_factory=list)
    citation: str = ""


@dataclass
class Atom:
    left: str
    operator: str
    right: str


@dataclass
class InSet:
    left: str
    values: list[str]


@dataclass
class Not:
    operand: "Formula"


@dataclass
class And:
    operands: list["Formula"]


@dataclass
class Or:
    operands: list["Formula"]


@dataclass
class Implies:
    premise: "Formula"
    conclusion: "Formula"


@dataclass
class ForAll:
    variable: str
    enum: str
    body: "Formula"


@dataclass
class Exists:
    variable: str
    enum: str
    body: "Formula"


@dataclass
class Count:
    variable: str
    enum: str
    body: "Formula"
    operator: str
    bound: str


@dataclass
class Can:
    operand: "Formula"


@dataclass
class Eventually:
    operand: "Formula"


Formula = Union[Atom, InSet, Not, And, Or, Implies, ForAll, Exists, Count, Can, Eventually]


@dataclass
class Invariant:
    line: int
    name: str
    formula: Formula
    why: str = ""
    assumes: list[str] = field(default_factory=list)
    citation: str = ""


@dataclass
class Predicate:
    line: int
    name: str
    parameters: list[str]
    formula: Formula


@dataclass
class Function:
    line: int
    name: str
    parameters: list[str]
    path: str


@dataclass
class Constant:
    line: int
    name: str
    low: int
    high: int
    label: str = ""
    why: str = ""
    assumes: list[str] = field(default_factory=list)


@dataclass
class Premise:
    line: int
    name: str
    formula: Formula
    why: str = ""
    assumes: list[str] = field(default_factory=list)
    citation: str = ""


@dataclass
class Binding:
    """A definition of a field without a mark or of an enum variable as the value of the case whose formula holds, or the else value."""

    line: int
    # The enum variable or the path <Entity>.<field> of the field that the definition binds.
    target: str
    cases: list[tuple["Formula", str]]
    otherwise: str


@dataclass
class Assertion:
    line: int
    name: str
    mode: str
    formula: Formula
    why: str = ""
    assumes: list[str] = field(default_factory=list)
    citation: str = ""


@dataclass
class Mentions:
    named: set[str]
    # The sets of values that an `in` lists, by each value in them.
    listed: dict[str, set[frozenset[str]]]


@dataclass
class Module:
    name: str
    label: str = ""
    imports: list[tuple[int, str]] = field(default_factory=list)
    definitions: list[tuple[str, str, int]] = field(default_factory=list)
    terms: list[TermDefinition] = field(default_factory=list)
    enums: list[EnumDefinition] = field(default_factory=list)
    entities: list[EntityDefinition] = field(default_factory=list)
    derivations: list[Derivation] = field(default_factory=list)
    screens: list[Screen] = field(default_factory=list)
    declarations: list[Declaration] = field(default_factory=list)
    rules: list[Rule] = field(default_factory=list)
    invariants: list[Invariant] = field(default_factory=list)
    premises: list[Premise] = field(default_factory=list)
    bindings: list[Binding] = field(default_factory=list)
    assertions: list[Assertion] = field(default_factory=list)
    machines: list[Machine] = field(default_factory=list)
    requests: list[Request] = field(default_factory=list)
    reactions: list[Reaction] = field(default_factory=list)
    # The cases in which a clause applies an imported event that refuses, which expansion records for the checks.
    refusals: list[Refusal] = field(default_factory=list)
    scenarios: list[Scenario] = field(default_factory=list)
    joint_scenarios: list[JointScenario] = field(default_factory=list)
    unknowns: list[Unknown] = field(default_factory=list)
    laws: list[Law] = field(default_factory=list)
    constants: list[Constant] = field(default_factory=list)
    scopes: dict[str, int] = field(default_factory=dict)
    scope_lines: dict[str, int] = field(default_factory=dict)
    variables: list[EnumDefinition] = field(default_factory=list)
    rigid: list[str] = field(default_factory=list)
    mutable: dict[str, str] = field(default_factory=dict)
    # Expansion adds a variable for each parameter of an event, which the actor chooses anew at each step.
    choices: list[str] = field(default_factory=list)
    fair: list[tuple[int, str, str, list[str]]] = field(default_factory=list)
    predicates: list[Predicate] = field(default_factory=list)
    functions: list[Function] = field(default_factory=list)
    sources: list[tuple[int, Path]] = field(default_factory=list)
    # Why a slice of an entity that another file also declares stays apart, by the line of the slice.
    slice_conflicts: dict[int, str] = field(default_factory=dict)
    # The entity of every machine that the module declares or imports, also of an imported machine that its checks leave out.
    machine_entities: dict[str, str] = field(default_factory=dict)
    # The module of every file that the module imports directly or through another import, with everything that file imports.
    closures: dict[Path, "Module"] = field(default_factory=dict)
    # The combinations of actor, action, and entity whose rules an imported file checks, so the importing module leaves them out.
    settled: set[tuple[str, str, str]] = field(default_factory=set)
    # The texts that the statements name alone and the sets of values that they list, which expansion records before it spells out comparisons value by value.
    mentions: Mentions | None = None

    def locate(self, line: int) -> tuple[Path | None, int]:
        for offset, path in reversed(self.sources):
            if line > offset:
                return path, line - offset
        return None, line

    def imported(self, line: int) -> bool:
        return self.locate(line)[0] is not None
