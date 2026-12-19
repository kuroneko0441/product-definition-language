"""Event sequences that together accept every reachable clause and show each refusal once, for testing an implementation."""

import json
from dataclasses import dataclass, field

from .checks import Analysis, Index, Move, Step, System, analyze, scenario_step, unfold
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


def move_key(system: System, move: Move) -> tuple:
    """Names the steps of a move by their machines, events, actors, and chosen values, which do not depend on where the module declares them."""
    steps = (system.step(step) for step in unfold([move]))
    return tuple((step.machine, step.event, tuple(sorted(step.actors)), tuple(sorted(step.chosen.items()))) for step in steps)


class Paths:
    """The shortest paths to each configuration that come first by the names of their steps, so moving a declaration picks the same paths."""

    def __init__(self, system: System):
        self.depth: dict[tuple, int] = {}
        for config, parent in system.seen.items():
            self.depth[config] = 0 if parent is None else self.depth[parent] + 1
        self.key: dict[tuple, tuple] = {}
        self.parent: dict[tuple, tuple[tuple, Move]] = {}
        for config in sorted(system.seen, key=self.depth.__getitem__):
            if system.seen[config] is None:
                self.key[config] = (tuple(sorted(system.assignment(config).items())),)
            for move in system.moves.get(config, ()):
                successor = move.successor
                if self.depth.get(successor) != self.depth[config] + 1:
                    continue
                candidate = (*self.key[config], move_key(system, move))
                if successor not in self.key or candidate < self.key[successor]:
                    self.key[successor] = candidate
                    self.parent[successor] = (config, move)

    def order(self, config: tuple) -> tuple[int, tuple]:
        return self.depth[config], self.key[config]

    def trail(self, config: tuple) -> tuple[tuple, list[Move]]:
        """Returns the start and the moves of the chosen path to a configuration, with the imported events that each move takes first."""
        path: list[Move] = []
        while config in self.parent:
            config, move = self.parent[config]
            path += reversed(unfold([move]))
        return config, list(reversed(path))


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


def accepting(analysis: Analysis, system: System, paths: Paths) -> list[Scenario]:
    """Covers every reachable clause, taking the deepest clause first so that its path also covers the clauses before it."""
    first: dict[Goal, tuple[int, tuple, tuple, Move]] = {}
    for config in system.seen:
        depth, key = paths.order(config)
        for move in system.moves.get(config, ()):
            candidate = (depth, (*key, move_key(system, move)), config, move)
            known = first.get(goal(system, move))
            if known is None or candidate[:2] < known[:2]:
                first[goal(system, move)] = candidate
    covered: set[Goal] = set()
    scenarios = []
    for chosen in sorted(first, key=lambda k: (-first[k][0], first[k][1], k)):
        if chosen in covered:
            continue
        _, _, config, move = first[chosen]
        root, before = paths.trail(config)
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


def refusing(analysis: Analysis, system: System, index: Index, paths: Paths) -> list[Scenario]:
    """Shows each state and event of a machine that the module refuses, at the first configuration that reaches it."""
    seen: set[tuple[str, str, str]] = set()
    scenarios = []
    for config in sorted(system.seen, key=paths.order):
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
                root, moves = paths.trail(config)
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
    paths = Paths(system)
    return ScenarioSet(module.name, accepting(analysis, system, paths) + refusing(analysis, system, analysis.index, paths))


def entry(scenario: Scenario) -> dict:
    """The parts of a scenario that an app replays, without the lines, run names, and wording that change when only the text of a module does."""
    return {
        "steps": [
            {"event": step.event, "machine": step.machine, "actors": sorted(step.actors), "chosen": dict(sorted(step.chosen.items()))}
            for step in scenario.steps
        ],
        "start": dict(sorted(scenario.start.items())),
        "end": None if scenario.end is None else dict(sorted(scenario.end.items())),
    }


def canonical(item: dict) -> str:
    return json.dumps(item, ensure_ascii=False, sort_keys=True)


def record(sets: list[ScenarioSet]) -> dict:
    """The scenarios of each module as one snapshot, which an app commits and replays against its implementation."""
    modules = {}
    for each in sorted(sets, key=lambda s: s.module):
        modules[each.module] = {"enumerated": each.enumerated, "scenarios": sorted((entry(s) for s in each.scenarios), key=canonical)}
    return {"modules": modules}


def values_text(values: dict) -> str:
    return " & ".join(f"{name} = {value}" for name, value in values.items())


def step_text(step: dict) -> str:
    name = f"{step['machine']}.{step.get('event', '')}" if step.get("machine") else step.get("event", "")
    chosen = step.get("chosen") or {}
    given = f"({', '.join(f'{key} = {value}' for key, value in chosen.items())})" if chosen else ""
    actors = step.get("actors") or []
    by = f" @{actors[0]}" if len(actors) == 1 else f" @({', '.join(actors)})" if actors else ""
    return f"{name}{given}{by}"


def summary(item: dict) -> str:
    end = item.get("end")
    steps = ", ".join(step_text(step) for step in item.get("steps", []))
    return f"{values_text(item.get('start', {}))} -> {steps} -> {'refused' if end is None else values_text(end)}"


def differences(expected: dict, actual: dict) -> list[str]:
    """Names each module and scenario that the snapshot and the product definition disagree on."""
    lines = []
    old, new = expected.get("modules", {}), actual.get("modules", {})
    for name in sorted(old.keys() | new.keys()):
        if name not in new or name not in old:
            having, lacking = ("snapshot", "definition") if name in old else ("definition", "snapshot")
            lines.append(f"{name}: the {having} has the module and the {lacking} does not")
            continue
        before, after = old[name], new[name]
        if before.get("enumerated") != after.get("enumerated"):
            told = [json.dumps(side.get("enumerated")) for side in (before, after)]
            lines.append(f"{name}: enumerated {told[0]} in the snapshot, {told[1]} in the definition")
        theirs = {canonical(item): item for item in before.get("scenarios", [])}
        ours = {canonical(item): item for item in after.get("scenarios", [])}
        lines += [f"{name}: only in the snapshot: {summary(theirs[key])}" for key in sorted(theirs.keys() - ours.keys())]
        lines += [f"{name}: only in the definition: {summary(ours[key])}" for key in sorted(ours.keys() - theirs.keys())]
    return lines
