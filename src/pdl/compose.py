"""Composition of steps that span files: reactions to imported events and imported events that a clause applies."""

from dataclasses import replace

from typing import TypeVar

from .model import And, Change, Formula, Handling, Machine, Module, Not, Or, Reaction, Refusal, Request, Transition

Problem = tuple[str, str, int, tuple[str, ...]]
Case = tuple[list[Formula], list[tuple[str, str]]]
Owner = TypeVar("Owner", Machine, Request)


def joined(parts: list[Formula]) -> Formula:
    if not parts:
        return And([])
    return parts[0] if len(parts) == 1 else And(parts)


def cause_of(module: Module, reaction: Reaction) -> Machine | Request | None:
    """Returns the imported machine or event without a machine whose event the reaction names, or None when the module has none."""
    if reaction.machine:
        # Expansion names the copy of a machine of an entity after its instance, such as Order1.Flow.
        machine = next((machine for machine in module.machines if machine.name.rpartition(".")[2] == reaction.machine), None)
        return machine if machine is not None and reaction.event in machine.events else None
    return next((request for request in module.requests if request.name == reaction.event), None)


def same_file(module: Module, first: int, second: int) -> bool:
    return module.locate(first)[0] == module.locate(second)[0]


def reaction_changes(reaction: Reaction) -> list[Change]:
    """Returns the changes of the clauses of a reaction, each with the guard of its clause as a condition and the line of its clause."""
    changes = []
    for clause in reaction.clauses:
        guard = joined(clause.conditions) if clause.conditions else None
        for path, value in clause.updates:
            changes.append(Change("", "", path, value, guard, line=clause.line))
        for change in clause.changes:
            parts = [part for part in (guard, change.condition) if part is not None]
            condition = None if not parts else parts[0] if len(parts) == 1 else And(parts)
            changes.append(replace(change, condition=condition, line=clause.line))
    return changes


def attach_reactions(module: Module) -> Module:
    """Returns the module whose imported events also take the changes of the reactions to them, leaving the shared definitions unchanged."""
    if not module.reactions:
        return module
    added: dict[tuple[int, str], list[tuple[int, list[Change]]]] = {}
    for reaction in module.reactions:
        cause = cause_of(module, reaction)
        if cause is None or same_file(module, cause.line, reaction.line):
            continue
        added.setdefault((id(cause), reaction.event), []).append((reaction.line, reaction_changes(reaction)))

    def reacted(owner: Machine | Request) -> list[Transition]:
        transitions = []
        for transition in owner.transitions:
            found = added.get((id(owner), transition.event), [])
            if found:
                changes = [change for _, extra in found for change in extra]
                lines = tuple(line for line, _ in found)
                transition = replace(transition, changes=[*transition.changes, *changes], reacted=(*transition.reacted, *lines))
            transitions.append(transition)
        return transitions

    touched = {key[0] for key in added}
    machines = [replace(machine, transitions=reacted(machine)) if id(machine) in touched else machine for machine in module.machines]
    requests = [replace(request, transitions=reacted(request)) if id(request) in touched else request for request in module.requests]
    return replace(module, machines=machines, requests=requests)


def applied_names(owner: Machine | Request) -> set[str]:
    return {name for transition in owner.transitions for name in transition.applies}


class Applier:
    """Replaces each clause that applies an imported event with one copy for each case in which that event accepts."""

    def __init__(self, module: Module, problems: list[Problem]):
        self.module = module
        self.problems = problems
        self.requests = {request.name: request for request in module.requests}
        self.cases: dict[str, tuple[list[Case], Formula | None] | None] = {}
        self.composed: dict[str, list[Transition]] = {}
        self.used: set[str] = set()
        self.refusals: list[Refusal] = []
        self.refused: dict[str, list[Handling]] = {}

    def outcomes(self, name: str) -> tuple[list[Case], Formula | None] | None:
        """Returns the conditions and the assignments of each case in which an event accepts, and the formula of the cases in which it refuses, which is None when it never refuses."""
        if name in self.cases:
            return self.cases[name]
        self.cases[name] = None
        request = self.requests[name]
        accepting: list[Case] = [(transition.conditions, transition.updates) for transition in self.transitions(request)]
        guarded = [handling for handling in request.handlings if handling.conditions]
        accepting += [(handling.conditions, []) for handling in guarded if handling.kind != "reject"]
        named = [joined(conditions) for conditions, _ in accepting] + [joined(handling.conditions) for handling in guarded]
        for handling in request.handlings:
            if not handling.conditions and handling.kind != "reject":
                accepting.append(([Not(Or(named))] if named else [], []))
        refusing = Not(Or([joined(conditions) for conditions, _ in accepting])) if accepting else And([])
        # An event that accepts in a case without conditions never refuses.
        self.cases[name] = (accepting, None if any(not conditions for conditions, _ in accepting) else refusing)
        return self.cases[name]

    def problem(self, transition: Transition, owner: tuple[str, ...], message: str, name: str) -> None:
        found = ("UNDEFINED", message, transition.line, (*owner, name))
        if found not in self.problems:
            self.problems.append(found)

    def valid(self, transition: Transition, owner: tuple[str, ...], name: str) -> bool:
        request = self.requests.get(name)
        if request is None:
            self.problem(transition, owner, f"{name} that the clause applies is not an event without a machine", name)
            return False
        if same_file(self.module, request.line, transition.line):
            message = f"{name} belongs to the file of the clause, which sets what the event sets with its own changes"
            self.problem(transition, owner, message, name)
            return False
        if request.parameters:
            self.problem(transition, owner, f"{name} that the clause applies takes parameters, which a clause cannot give", name)
            return False
        return True

    def transitions(self, owner: Machine | Request) -> list[Transition]:
        """Returns the clauses of a machine or an event without a machine with every event that they apply composed into them."""
        key = f"{type(owner).__name__}:{owner.name}"
        if key not in self.composed:
            self.compose(owner, key)
        return self.composed[key]

    def compose(self, owner: Machine | Request, key: str) -> None:
        self.composed[key], self.refused[key] = self.composed_clauses(owner, owner.transitions, True)

    def composed_clauses(self, owner: Machine | Request, transitions: list[Transition], record: bool) -> tuple[list[Transition], list[Handling]]:
        """Returns the clauses with the cases of the events that they apply, and the refusals of the cases in which those events refuse."""
        result: list[Transition] = []
        refused: list[Handling] = []
        title = (owner.name,) if isinstance(owner, Request) else (owner.name.rpartition(".")[2],)
        for transition in transitions:
            copies = [transition]
            for name in transition.applies:
                if not self.valid(transition, title, name):
                    continue
                outcome = self.outcomes(name)
                if outcome is None:
                    self.problem(transition, title, f"{name} applies itself through the events that it applies", name)
                    continue
                self.used.add(name)
                accepting, refusing = outcome
                machine = owner.name if isinstance(owner, Machine) else ""
                for copy in copies if refusing is not None else []:
                    conditions = [*copy.conditions, refusing]
                    if record:
                        self.refusals.append(Refusal(copy.line, machine, copy.event, name, replace(copy, conditions=conditions)))
                    # The step of the clause cannot happen when the applied event refuses, so the event is refused in that case.
                    refused.append(Handling(copy.line, "reject", copy.source or "*", copy.event, conditions=conditions, variant=1))
                copies = [
                    replace(copy, conditions=[*copy.conditions, *conditions], updates=[*copy.updates, *updates])
                    for copy in copies
                    for conditions, updates in accepting
                ]
            # The copies after the first repeat the findings about the clause, as the copies of expansion do.
            result += [replace(copy, applies=[], variant=transition.variant + number) for number, copy in enumerate(copies)]
        return result, refused


def apply_events(module: Module, problems: list[Problem]) -> Module:
    """Returns the expanded module whose clauses take the cases of the imported events that they apply, without those events on their own."""
    if not any(applied_names(owner) for owner in (*module.machines, *module.requests)):
        return module
    applier = Applier(module, problems)

    def composed(owner: Owner) -> Owner:
        if not applied_names(owner):
            return owner
        transitions = applier.transitions(owner)
        shadows, _ = applier.composed_clauses(owner, owner.shadows, False)
        handlings = [*owner.handlings, *applier.refused[f"{type(owner).__name__}:{owner.name}"]]
        return replace(owner, transitions=transitions, handlings=handlings, shadows=shadows)

    machines = [composed(machine) for machine in module.machines]
    requests = [composed(request) for request in module.requests]
    # An applied event happens only in the steps of the clauses that apply it.
    requests = [request for request in requests if request.name not in applier.used]
    return replace(module, machines=machines, requests=requests, refusals=applier.refusals)
