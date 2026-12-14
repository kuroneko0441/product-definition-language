"""Event sequences that together accept every reachable clause and show each refusal once, for testing an implementation."""

from dataclasses import dataclass, field

from .checks import Analysis, Index, Move, Step, System, analyze, scenario_step
from .ground import chosen_variable
from .model import Machine, Module


@dataclass
class Scenario:
    steps: list[Step]
    start: dict[str, str]
    # The values of the machines after the last step, or None when the last step is refused.
    end: dict[str, str] | None
    # The clauses that the steps accept, each named by its machine, event, and line.
    covers: list[str] = field(default_factory=list)
    run: str = ""


@dataclass
class ScenarioSet:
    module: str
    scenarios: list[Scenario]
    # False when the states pass the enumeration limit, so no scenario was generated.
    enumerated: bool = True


def clause_name(system: System, module: Module, position: int) -> str:
    action = system.actions[position]
    owner = f"{action.machine.split('.')[-1]}." if action.machine else ""
    path, line = module.locate(action.origin.line)
    return f"{owner}{action.origin.event}@{path.name + ':' if path else ''}{line}"


def machines_of(system: System, module: Module) -> list[Machine]:
    return [machine for machine in module.machines if machine.name in system.names]


def run_text(system: System, module: Module, name: str, moves: list[Move], end: tuple) -> str:
    """Writes a scenario as a run of several machines, or returns an empty text when a run cannot express it."""
    machines = machines_of(system, module)
    if system.rigid or any("." in machine.name for machine in machines):
        return ""
    events = []
    for move in moves:
        action = system.actions[move.action]
        # A run gives values to parameters only, so a guard that reads another free value cannot be replayed.
        if any(variable not in module.choices for variable in action.free):
            return ""
        parameters = (
            next((m.parameters.get(action.origin.event, []) for m in machines if m.name == action.machine), [])
            if action.machine
            else next((r.parameters for r in module.requests if r.name == action.origin.event), [])
        )
        chosen = dict(move.chosen)
        values = [chosen[chosen_variable(action.machine, action.origin.event, parameter.name)] for parameter in parameters]
        given = f"({', '.join(values)})" if values else ""
        events.append(f"{action.machine}.{action.origin.event}{given}" if action.machine else f"{action.origin.event}{given}")
    start = " & ".join(f"{machine.name} = {machine.initial}" for machine in machines)
    expect = " & ".join(f"{machine.name} = {system.assignment(end)[machine.name]}" for machine in machines)
    return f"run {name}: {start} -> {', '.join(events)} -> {expect}"


Goal = tuple[str, str, int, str]


def goal(system: System, move: Move) -> Goal:
    """Names the clause of the module and the state that a move applies it in, so the copies for instances, parameter values, and cases count once."""
    action = system.actions[move.action]
    return action.machine.split(".")[-1], action.origin.event, action.origin.line, action.origin.source


def accepting(analysis: Analysis, system: System) -> list[Scenario]:
    """Covers every reachable clause, taking the deepest clause first so that its path also covers the clauses before it."""
    first: dict[Goal, tuple[tuple, Move]] = {}
    depth: dict[tuple, int] = {}
    for config, parent in system.seen.items():
        depth[config] = 0 if parent is None else depth[parent] + 1
        for move in system.moves.get(config, ()):
            first.setdefault(goal(system, move), (config, move))
    covered: set[Goal] = set()
    scenarios = []
    for key in sorted(first, key=lambda k: (-depth[first[k][0]], k[2], k)):
        if key in covered:
            continue
        config, move = first[key]
        root, before = system.trail(config)
        moves = [*before, move]
        covered.update(goal(system, m) for m in moves)
        start = system.assignment(root)
        end = system.assignment(move.successor)
        name = f"scenario_{len(scenarios) + 1}"
        scenarios.append(
            Scenario(
                [system.step(m) for m in moves],
                start,
                end,
                [clause_name(system, analysis.module, m.action) for m in moves],
                run_text(system, analysis.module, name, moves, move.successor),
            )
        )
    return scenarios


def refused_step(machine: Machine, event: str) -> Step:
    handlings = [handling for handling in machine.handlings if handling.event == event]
    actors = next((h.actors for h in handlings if h.actors), [])
    actors = actors or next((t.actors for t in machine.transitions if t.event == event), [])
    return Step(event, machine.name, list(actors), {})


def refusing(analysis: Analysis, system: System, index: Index) -> list[Scenario]:
    """Shows each state and event of a machine that the module refuses, at the first configuration that reaches it."""
    seen: set[tuple[str, str, str]] = set()
    scenarios = []
    for config in system.seen:
        assignment = system.assignment(config)
        accepted = {(system.actions[m.action].machine, system.actions[m.action].origin.event) for m in system.moves.get(config, ())}
        for machine in machines_of(system, analysis.module):
            if machine.replica or analysis.module.imported(machine.line) or assignment[machine.name] in machine.terminals:
                continue
            state = assignment[machine.name]
            for event in machine.events:
                key = (machine.name, state, event)
                if key in seen or (machine.name, event) in accepted:
                    continue
                if scenario_step(machine, state, event, assignment, index)[0] != "refused":
                    continue
                seen.add(key)
                root, moves = system.trail(config)
                scenarios.append(
                    Scenario(
                        [*(system.step(m) for m in moves), refused_step(machine, event)],
                        system.assignment(root),
                        None,
                        [clause_name(system, analysis.module, m.action) for m in moves],
                    )
                )
    return scenarios


def generate(module: Module) -> ScenarioSet:
    analysis = analyze(module)
    if analysis.system is None:
        return ScenarioSet(module.name, [], enumerated=not analysis.limited)
    system = analysis.system
    return ScenarioSet(module.name, accepting(analysis, system) + refusing(analysis, system, analysis.index))
