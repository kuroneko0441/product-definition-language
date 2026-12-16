"""Grouping of imported states whose values split into a lower layer and units that step on their own or together."""

from collections import deque
from collections.abc import Callable, Hashable, Iterator
from dataclasses import dataclass, field
from math import prod

from .graphs import components, labeled_classes, stuttered
from .ground import terms
from .kernel import Action, Assign
from .model import And, Atom, Formula, Implies, InSet, Not, Or

Successors = Callable[[tuple, list[Action]], Iterator[tuple[Action, tuple]]]
Check = Callable[[Formula, dict[str, str]], bool]


@dataclass
class Piece:
    """A part of the conditions of a step that shares no chosen value with its other parts, so it holds or fails on its own."""

    names: frozenset[str]
    chosen: frozenset[str]
    formulas: list[Formula]
    holds: Callable[[dict[str, str], dict[str, str]], bool]


@dataclass
class Splitter:
    """Splits the conditions of a step into pieces, and tests a formula over a configuration."""

    pieces: Callable[[Action], list[Piece] | None]
    check: Check


def conjuncts(formula: Formula) -> list[Formula]:
    if isinstance(formula, And):
        return [part for operand in formula.operands for part in conjuncts(operand)]
    return [formula]


def plain(formula: Formula) -> bool:
    """Tells whether a formula has no quantifier, so that its terms are all the values it reads."""
    if isinstance(formula, (Atom, InSet)):
        return True
    if isinstance(formula, Not):
        return plain(formula.operand)
    if isinstance(formula, (And, Or)):
        return all(plain(operand) for operand in formula.operands)
    if isinstance(formula, Implies):
        return plain(formula.premise) and plain(formula.conclusion)
    return False


def split_conditions(
    before: list[Formula],
    after: list[Formula],
    combinations: list[dict[str, str]],
    names: set[str],
    check: Check,
) -> list[Piece] | None:
    """Splits the conditions of a step into pieces that read no chosen value in common, or returns None when it cannot.

    The conditions after the step read the values that the step sets, and the others read the values before it.
    """
    if not combinations:
        return None
    listed = [(part, False) for formula in before for part in conjuncts(formula)]
    listed += [(part, True) for formula in after for part in conjuncts(formula)]
    if not all(plain(formula) for formula, _ in listed):
        return None
    chosen = set(combinations[0])
    reads = [set(terms(formula)) for formula, _ in listed]
    owners = list(range(len(listed)))

    def owner(number: int) -> int:
        while owners[number] != number:
            number = owners[number]
        return number

    first_reader: dict[str, int] = {}
    for number, read in enumerate(reads):
        for value in sorted(read & chosen):
            owners[owner(number)] = owner(first_reader.setdefault(value, number))
    members: dict[int, list[int]] = {}
    for number in range(len(listed)):
        members.setdefault(owner(number), []).append(number)
    groups = list(members.values())
    values = [sorted(set().union(*(reads[number] for number in group)) & chosen) for group in groups]
    choices = [list(dict.fromkeys(tuple(combination[value] for value in group) for combination in combinations)) for group in values]
    every = {tuple(combination[value] for group in values for value in group) for combination in combinations}
    # The facts over the chosen values can tie the choices of two pieces, which then hold only together.
    if prod(len(options) for options in choices) != len(every):
        groups = [[number for group in groups for number in group]]
        values = [sorted(set().union(*reads) & chosen)]
        choices = [list(dict.fromkeys(tuple(combination[value] for value in values[0]) for combination in combinations))]
    pieces = []
    for group, chosen_values, options in zip(groups, values, choices):
        read = set().union(*(reads[number] for number in group))
        formulas = [listed[number][0] for number in group]
        pieces.append(
            Piece(
                frozenset(read & names),
                frozenset(chosen_values),
                formulas,
                piece_test(
                    [listed[number][0] for number in group if not listed[number][1]],
                    [listed[number][0] for number in group if listed[number][1]],
                    [dict(zip(chosen_values, option)) for option in options],
                    check,
                ),
            )
        )
    return pieces


def piece_test(
    before: list[Formula], after: list[Formula], options: list[dict[str, str]], check: Check
) -> Callable[[dict[str, str], dict[str, str]], bool]:
    def holds(assignment: dict[str, str], changes: dict[str, str]) -> bool:
        for option in options:
            current = {**option, **assignment}
            if all(check(formula, current) for formula in before) and all(check(formula, {**current, **changes}) for formula in after):
                return True
        return False

    return holds


def lower_reading(formulas: list[Formula], lower: set[str], others: set[str]) -> tuple[list[Formula], set[str]]:
    """Returns the largest parts of the formulas that read only the lower values, and the lower values that a part also reading other values compares.

    The truth of those parts and these values decide every formula once the other values are given.
    """
    whole: list[Formula] = []
    raw: set[str] = set()

    def visit(formula: Formula) -> None:
        read = set(terms(formula))
        if not read & others:
            if read & lower and formula not in whole:
                whole.append(formula)
            return
        if isinstance(formula, (Atom, InSet)):
            raw.update(read & lower)
        elif isinstance(formula, Not):
            visit(formula.operand)
        elif isinstance(formula, (And, Or)):
            for operand in formula.operands:
                visit(operand)
        elif isinstance(formula, Implies):
            visit(formula.premise)
            visit(formula.conclusion)
        else:
            raw.update(read & lower)

    for formula in formulas:
        visit(formula)
    return whole, raw


def spread(config: tuple, positions: list[int], values: tuple) -> tuple:
    changed = list(config)
    for position, value in zip(positions, values):
        changed[position] = value
    return tuple(changed)


# A step of a unit as the number of the joint step that it belongs to, or -1 for a step of the unit alone, and the number of its lower context.
Label = tuple[int, int]


Path = list[tuple[Action, tuple]]


@dataclass
class Exits:
    """The paths through steps that keep a class to a step into each other class, and to each step that can repeat in the class."""

    leaving: list[tuple[Path, Action, tuple]]
    repeating: list[tuple[Path, Action, tuple]]


def exits_within(start: tuple, classes: dict[tuple, int], steps_of: Callable[[tuple], list[tuple[Action, tuple]]]) -> Exits:
    home = classes[start]
    parents: dict[tuple, tuple[tuple, Action] | None] = {start: None}
    inert: dict[tuple, list[tuple[Action, tuple]]] = {}
    leaving: dict[int, tuple[tuple, Action, tuple]] = {}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        inert[current] = []
        for action, target in steps_of(current):
            if classes[target] != home:
                leaving.setdefault(classes[target], (current, action, target))
                continue
            inert[current].append((action, target))
            if target not in parents:
                parents[target] = (current, action)
                queue.append(target)
    repeating: dict[str, tuple[tuple, Action, tuple]] = {}
    for component in components(inert, lambda node: [target for _, target in inert[node]]):
        for node in component:
            for action, target in inert[node]:
                if target in component and (len(component) > 1 or target == node):
                    repeating.setdefault(action.label, (node, action, target))

    def walked(node: tuple) -> Path:
        path: Path = []
        while (parent := parents[node]) is not None:
            path.append((parent[1], node))
            node = parent[0]
        return list(reversed(path))

    return Exits(
        [(walked(source), action, target) for source, action, target in leaving.values()],
        [(walked(source), action, target) for source, action, target in repeating.values()],
    )


@dataclass
class Moves:
    """The steps from each value of the lower layer and of each unit, which together give the steps of a value of the group."""

    lower: dict[tuple, list[tuple[Action, tuple]]]
    units: list[dict[tuple, list[tuple[Label, Action, tuple]]]]
    context: dict[tuple, int]
    involved: dict[int, list[int]]
    # The exits of the lower class of each lower value, found once the search of a class reaches the value.
    exits: dict[tuple, Exits] = field(default_factory=dict)


@dataclass
class Composite:
    """The classes of a group whose lower layer and units are grouped apart, combined over the classes that they reach together."""

    lower_places: list[int]
    lower: dict[tuple, int]
    unit_places: list[list[int]]
    units: list[dict[tuple, int]]
    combined: dict[tuple, int] | None
    moves: Moves

    def split(self, part: tuple) -> tuple[tuple, list[tuple]]:
        return tuple(part[place] for place in self.lower_places), [tuple(part[place] for place in places) for places in self.unit_places]

    def join(self, lower: tuple, units: list[tuple]) -> tuple:
        values: list[str] = [""] * (len(self.lower_places) + sum(len(places) for places in self.unit_places))
        for place, value in zip(self.lower_places, lower):
            values[place] = value
        for places, unit in zip(self.unit_places, units):
            for place, value in zip(places, unit):
                values[place] = value
        return tuple(values)

    def node(self, lower: tuple, units: list[tuple]) -> tuple:
        return self.lower.get(lower), *(classes.get(unit) for classes, unit in zip(self.units, units))

    def unit_steps(self, lower: tuple, units: list[tuple]) -> Iterator[tuple[Action, list[tuple]]]:
        """Yields the steps of the units from their values under the context of the lower values, with the values of the units that each leads to."""
        context = self.moves.context.get(lower)
        together: dict[int, dict[int, tuple[Action, tuple]]] = {}
        for number, unit in enumerate(units):
            for (step, label_context), action, target in self.moves.units[number].get(unit, []):
                if label_context != context:
                    continue
                if step < 0:
                    yield action, [*units[:number], target, *units[number + 1 :]]
                else:
                    together.setdefault(step, {})[number] = (action, target)
        for step, found in together.items():
            if len(found) == len(self.moves.involved[step]):
                following = list(units)
                action = next(iter(found.values()))[0]
                for number, (_, target) in found.items():
                    following[number] = target
                yield action, following

    def lower_exits(self, lower: tuple) -> Exits:
        """Returns a path through lower steps that keep the lower class to each step into another lower class, and to each step that can repeat in it."""
        if lower not in self.moves.exits:
            self.moves.exits[lower] = exits_within(lower, self.lower, lambda part: self.moves.lower.get(part, []))
        return self.moves.exits[lower]

    def exits(self, part: tuple) -> list[tuple[list[tuple[Action, tuple]], Action, tuple]]:
        """Returns a path through steps of the group that keep the class of a part to a step into each other class, and to each step that can repeat in it.

        The search takes one value of each combination of a lower class and unit classes, because the values of one such combination reach the same combinations.
        """
        home = self[part]
        start_lower, start_units = self.split(part)
        first = self.node(start_lower, start_units)
        witness = {first: (start_lower, start_units)}
        parents: dict[tuple, tuple[tuple, list[tuple[Action, tuple]]] | None] = {first: None}
        inert: dict[tuple, list[tuple[list[tuple[Action, tuple]], Action, tuple, tuple]]] = {}
        leaving: dict[object, tuple[tuple, list[tuple[Action, tuple]], Action, tuple]] = {}
        repeating: dict[str, tuple[tuple, list[tuple[Action, tuple]], Action, tuple]] = {}
        queue = deque([first])
        while queue:
            node = queue.popleft()
            lower, units = witness[node]
            inert[node] = []
            found = self.lower_exits(lower)
            moving = [([(step, self.join(reached, units)) for step, reached in path], action, target, units) for path, action, target in found.leaving]
            moving += [([], action, lower, following) for action, following in self.unit_steps(lower, units)]
            for path, action, target_lower, target_units in moving:
                target = self.join(target_lower, target_units)
                number = self[target]
                if number != home:
                    leaving.setdefault(number, (node, path, action, target))
                    continue
                following = self.node(target_lower, target_units)
                inert[node].append((path, action, target, following))
                if following not in witness:
                    witness[following] = (target_lower, target_units)
                    parents[following] = (node, [*path, (action, target)])
                    queue.append(following)
            for path, action, target in found.repeating:
                walked = [(step, self.join(reached, units)) for step, reached in path]
                repeating.setdefault(action.label, (node, walked, action, self.join(target, units)))
        for component in components(inert, lambda node: [following for *_, following in inert[node]]):
            for node in component:
                for path, action, target, following in inert[node]:
                    if following in component and (len(component) > 1 or following == node):
                        repeating.setdefault(action.label, (node, path, action, target))
        result = []
        for node, path, action, target in [*leaving.values(), *repeating.values()]:
            walked: list[tuple[Action, tuple]] = []
            current = node
            while (parent := parents[current]) is not None:
                walked = [*parent[1], *walked]
                current = parent[0]
            result.append(([*walked, *path], action, target))
        return result

    def get(self, part: tuple, default: object = None) -> object:
        number = self.lower.get(tuple(part[place] for place in self.lower_places))
        if number is None:
            return default
        key = [number]
        for places, classes in zip(self.unit_places, self.units):
            found = classes.get(tuple(part[place] for place in places))
            if found is None:
                return default
            key.append(found)
        if self.combined is None:
            return tuple(key)
        return self.combined.get(tuple(key), default)

    def __getitem__(self, part: tuple) -> object:
        # A part that no start reaches stands for itself, which no class number equals.
        return self.get(part, ("unreached", part))


def dependent(name: str, depends: dict[str, set[str]]) -> set[str]:
    """Returns the values that the steps which change a value read and change, followed through those steps."""
    found = {name}
    stack = [name]
    while stack:
        for other in depends[stack.pop()]:
            if other not in found:
                found.add(other)
                stack.append(other)
    return found


def lower_layers(held: set[str], steps: list[Action], touched: Callable[[Action], set[str]]) -> list[set[str]]:
    """Returns the sets of values that steps change without reading or changing the rest of the group, the lowest first.

    The lowest set holds the values at the least height above the values that no step changes, so a machine that reads a machine of the lower set stays above it.
    The other set holds every value that does not lead to the whole group.
    """
    depends: dict[str, set[str]] = {name: set() for name in held}
    for action in steps:
        for name, _ in action.updates:
            if name in held:
                depends[name] |= touched(action) & held
    widest = {name for name in held if dependent(name, depends) != held}
    height: dict[str, int] = {}
    for component in components([(name,) for name in sorted(held)], lambda node: [(other,) for other in depends[node[0]]]):
        members = {name for (name,) in component}
        below = [height[other] for name in members for other in depends[name] if other not in members]
        for name in members:
            height[name] = max(below, default=-1) + 1
    changed = {name for action in steps for name, _ in action.updates} & held
    least = min((height[name] for name in changed), default=0)
    lowest = {name for name in widest if height[name] <= least}
    return [lowest, widest] if lowest and lowest != widest else [widest]


def units_of(upper: set[str], steps: list[Action], split: dict[int, list[Piece]]) -> dict[str, str]:
    """Joins the upper values that one piece of a step reads together, and the values that a step of a machine reads and changes."""
    owners = {name: name for name in sorted(upper)}

    def owner(name: str) -> str:
        while owners[name] != name:
            name = owners[name]
        return name

    for action in steps:
        joined = [set(piece.names & upper) for piece in split[id(action)]]
        if action.machine in upper:
            joined = [{action.machine, *({name for name, _ in action.updates} & upper)}.union(*joined)]
        for together in joined:
            ordered = sorted(together)
            for name in ordered[1:]:
                owners[owner(name)] = owner(ordered[0])
    return {name: owner(name) for name in upper}


def explore_part(
    positions: list[int], firsts: list[tuple], steps: list[Action], template: tuple, successors: Successors, limit: int
) -> dict[tuple, list[tuple[Action, tuple]]] | None:
    """Enumerates the values at the positions that the steps reach with the steps from each, or returns None past the limit."""
    taken: dict[tuple, list[tuple[Action, tuple]]] = {}
    queue = deque(firsts)
    found = set(firsts)
    while queue:
        part = queue.popleft()
        moves = taken[part] = []
        for action, successor in successors(spread(template, positions, part), steps):
            target = tuple(successor[position] for position in positions)
            moves.append((action, target))
            if target not in found:
                found.add(target)
                queue.append(target)
                if len(found) > limit:
                    return None
    return taken


@dataclass
class Unit:
    """The values of a group that its upper steps change apart from the other units, except through the steps that they take together."""

    names: list[str]
    positions: list[int]
    steps: list[Action]


def unit_graph(
    unit: Unit,
    contexts: list[tuple],
    lower_positions: list[int],
    names: list[str],
    template: tuple,
    firsts: list[tuple],
    found: "Layers",
    limit: int,
) -> dict[tuple, list[tuple[Label, Action, tuple]]] | None:
    """Enumerates the values of a unit that its steps reach under each lower context, labeling each step by its context and joint step."""
    own = set(unit.names)
    taken: dict[tuple, list[tuple[Label, Action, tuple]]] = {}
    queue = deque(firsts)
    reached = set(firsts)
    while queue:
        part = queue.popleft()
        moves = taken[part] = []
        for number, context in enumerate(contexts):
            assignment = dict(zip(names, spread(spread(template, lower_positions, context), unit.positions, part)))
            for action in unit.steps:
                if action.machine in own and assignment[action.machine] != action.origin.source:
                    continue
                changes = {name: update.value for name, update in action.updates if isinstance(update, Assign)}
                pieces = [piece for piece in found.split[id(action)] if piece.names & own or not piece.names & found.upper]
                if not all(piece.holds(assignment, changes) for piece in pieces):
                    continue
                target = tuple(changes.get(name, value) for name, value in zip(unit.names, part))
                moves.append(((found.joint.get(id(action), -1), number), action, target))
                if target not in reached:
                    reached.add(target)
                    queue.append(target)
                    if len(reached) > limit:
                        return None
    return taken


@dataclass
class Layers:
    """The lower layer of a group and its units, with the conditions of each upper step split into pieces."""

    lower: list[int]
    lower_steps: list[Action]
    units: list[Unit]
    split: dict[int, list[Piece]]
    upper: set[str]
    joint: dict[int, int]
    involved: dict[int, list[int]]


def layers(
    positions: list[int],
    names: list[str],
    steps: list[Action],
    touched: Callable[[Action], set[str]],
    pieces: Callable[[Action], list[Piece] | None],
    lower: set[str],
) -> Layers | None:
    """Splits a group into a lower layer and units, or returns None when its steps do not split it."""
    held = {names[position] for position in positions}
    upper = held - lower
    if not upper:
        return None
    lower_steps = [action for action in steps if touched(action) & held <= lower]
    upper_steps = [action for action in steps if not touched(action) & held <= lower]
    split: dict[int, list[Piece]] = {}
    for action in upper_steps:
        found = pieces(action)
        if found is None or not all(isinstance(update, Assign) for _, update in action.updates):
            return None
        split[id(action)] = found
    owners = units_of(upper, upper_steps, split)
    order = {name: number for number, name in enumerate(names)}
    grouped: dict[str, list[str]] = {}
    for name in sorted(upper, key=order.__getitem__):
        grouped.setdefault(owners[name], []).append(name)
    if len(grouped) + bool(lower) < 2:
        return None
    unit_of = {name: number for number, members in enumerate(grouped.values()) for name in members}
    involved: dict[int, list[int]] = {}
    for action in upper_steps:
        read = {name for piece in split[id(action)] for name in piece.names & upper}
        changed = {name for name, _ in action.updates} & upper
        machine = {action.machine} & upper
        involved[id(action)] = sorted({unit_of[name] for name in read | changed | machine})
    joint = {id(action): number for number, action in enumerate(upper_steps) if len(involved[id(action)]) > 1}
    units = []
    for number, members in enumerate(grouped.values()):
        mine = [action for action in upper_steps if number in involved[id(action)]]
        units.append(Unit(members, [order[name] for name in members], mine))
    lower_positions = sorted(order[name] for name in lower)
    return Layers(lower_positions, lower_steps, units, split, upper, joint, involved)


def composite_classes(
    positions: list[int],
    names: list[str],
    starts: list[tuple],
    steps: list[Action],
    shown: set[int],
    touched: Callable[[Action], set[str]],
    splitter: Splitter,
    successors: Successors,
    labeled: dict[int, tuple] | None,
    limit: int,
) -> Composite | None:
    """Groups the values of a group whose values are too many to enumerate by grouping its lower layer and each unit apart.

    The steps of the lower layer read nothing above it, and each upper step reads the lower layer only through the parts of its conditions that read nothing else.
    The lower values are grouped by those parts and the shown values into the classes that reach the same classes after steps that keep their class.
    Each unit is grouped by its steps under every context of those parts, and a step of several units carries its own label, so units in alike classes take the same joint steps.
    The classes of the lower layer and the units then form one smaller graph, whose own grouping joins the combinations that lead to the same values.
    """
    # A shadow tells the classes apart by the step that a reaction adds, which only the grouping of the whole group keeps.
    if labeled and any(id(action) in labeled for action in steps):
        return None
    held = {names[position] for position in positions}
    for lower in lower_layers(held, steps, touched):
        found = layers(positions, names, steps, touched, splitter.pieces, lower)
        grouped = None if found is None else grouped_layers(found, positions, names, starts, steps, shown, splitter, successors, limit)
        if grouped is not None:
            return grouped
    return None


def grouped_layers(
    found: Layers,
    positions: list[int],
    names: list[str],
    starts: list[tuple],
    steps: list[Action],
    shown: set[int],
    splitter: Splitter,
    successors: Successors,
    limit: int,
) -> Composite | None:
    """Groups the values of a group split into a lower layer and units, or returns None once a part passes the limit."""
    template = starts[0]
    lower_firsts = list(dict.fromkeys(tuple(config[position] for position in found.lower) for config in starts))
    lower_steps = explore_part(found.lower, lower_firsts, found.lower_steps, template, successors, limit)
    if lower_steps is None:
        return None
    upper_pieces = [piece for action in steps if id(action) in found.split for piece in found.split[id(action)]]
    chosen = set().union(*(piece.chosen for piece in upper_pieces))
    lower_names = [names[position] for position in found.lower]
    whole, raw = lower_reading([formula for piece in upper_pieces for formula in piece.formulas], set(lower_names), found.upper | chosen)
    shown_raw = [number for number, name in enumerate(lower_names) if name in raw]
    readings: dict[tuple, tuple] = {}
    for part in lower_steps:
        assignment = dict(zip(lower_names, part))
        readings[part] = tuple(splitter.check(formula, assignment) for formula in whole), tuple(part[number] for number in shown_raw)
    contexts: dict[tuple, tuple] = {}
    for part, reading in readings.items():
        contexts.setdefault(reading, part)
    context_number = {reading: number for number, reading in enumerate(contexts)}

    def seen_of(part_positions: list[int], part: tuple) -> tuple:
        return tuple(value for position, value in zip(part_positions, part) if position in shown)

    lower_labels = {part: (seen_of(found.lower, part), readings[part]) for part in lower_steps}
    plain_edges = {part: [target for _, target in moves] for part, moves in lower_steps.items()}
    lower_classes, diverging = stuttered(list(lower_steps), plain_edges, lower_labels)
    lower_moves: dict[int, list[int]] = {}
    for part, number in lower_classes.items():
        # A class that its values can stay in forever keeps a step to itself, so the combined graph keeps that it can.
        moving = [lower_classes[target] for target in plain_edges[part] if lower_classes[target] != number or part in diverging]
        lower_moves.setdefault(number, []).extend(moving)
    unit_classes = []
    unit_steps = []
    for unit in found.units:
        firsts = list(dict.fromkeys(tuple(config[position] for position in unit.positions) for config in starts))
        taken = unit_graph(unit, list(contexts.values()), found.lower, names, template, firsts, found, limit)
        if taken is None:
            return None
        unit_steps.append(taken)
        edges = {part: [(label, target) for label, _, target in moves] for part, moves in taken.items()}
        unit_classes.append(labeled_classes(list(edges), edges, {part: seen_of(unit.positions, part) for part in edges}))
    lower_first = representatives(lower_classes)
    lower = Lower(
        lower_classes,
        {number: list(dict.fromkeys(moves)) for number, moves in lower_moves.items()},
        {number: context_number[readings[part]] for number, part in lower_first.items()},
        {number: seen_of(found.lower, part) for number, part in lower_first.items()},
    )
    combined = combined_classes(found, starts, lower, unit_steps, unit_classes, shown, limit)
    place = {position: number for number, position in enumerate(positions)}
    lower_places = [place[position] for position in found.lower]
    unit_places = [[place[position] for position in unit.positions] for unit in found.units]
    context = {part: context_number[reading] for part, reading in readings.items()}
    involved = {number: found.involved[key] for key, number in found.joint.items()}
    moves = Moves(lower_steps, unit_steps, context, involved)
    return Composite(lower_places, lower_classes, unit_places, unit_classes, combined, moves)


@dataclass
class Lower:
    """The classes of the lower layer, with the classes that each class steps into, and the context and the shown values of its values."""

    classes: dict[tuple, int]
    moves: dict[int, list[int]]
    context: dict[int, int]
    seen: dict[int, tuple]


def representatives(classes: dict[tuple, int]) -> dict[int, tuple]:
    chosen: dict[int, tuple] = {}
    for part, number in classes.items():
        chosen.setdefault(number, part)
    return chosen


def combined_classes(
    found: Layers,
    starts: list[tuple],
    lower: Lower,
    unit_steps: list[dict[tuple, list[tuple[Label, Action, tuple]]]],
    unit_classes: list[dict[tuple, int]],
    shown: set[int],
    limit: int,
) -> dict[tuple, int] | None:
    """Groups the combinations of the classes that the starts reach, or returns None past the limit, which leaves each combination its own class."""
    local: list[dict[tuple[int, int], list[int]]] = []
    jointly: list[dict[tuple[int, int, int], int]] = []
    unit_seen: list[dict[int, tuple]] = []
    for unit, taken, classes in zip(found.units, unit_steps, unit_classes):
        moves: dict[tuple[int, int], list[int]] = {}
        together: dict[tuple[int, int, int], int] = {}
        chosen = representatives(classes)
        for number, part in chosen.items():
            for (step, context), _, target in taken[part]:
                if step < 0:
                    moves.setdefault((number, context), []).append(classes[target])
                else:
                    together[(number, context, step)] = classes[target]
        local.append(moves)
        jointly.append(together)
        unit_seen.append({number: tuple(value for position, value in zip(unit.positions, part) if position in shown) for number, part in chosen.items()})
    steps_together = sorted({(number, tuple(found.involved[key])) for key, number in found.joint.items()})
    firsts = []
    for config in starts:
        key = [lower.classes[tuple(config[position] for position in found.lower)]]
        key += [classes[tuple(config[position] for position in unit.positions)] for unit, classes in zip(found.units, unit_classes)]
        firsts.append(tuple(key))
    edges: dict[tuple, list[tuple]] = {}
    queue = deque(dict.fromkeys(firsts))
    reached = set(queue)
    while queue:
        node = queue.popleft()
        targets: list[tuple] = []
        current = lower.context[node[0]]
        targets += [(target, *node[1:]) for target in lower.moves.get(node[0], [])]
        for number in range(len(found.units)):
            for target in local[number].get((node[1 + number], current), []):
                targets.append((*node[: 1 + number], target, *node[2 + number :]))
        for step, members in steps_together:
            following = list(node)
            for member in members:
                move = jointly[member].get((node[1 + member], current, step))
                if move is None:
                    break
                following[1 + member] = move
            else:
                targets.append(tuple(following))
        edges[node] = list(dict.fromkeys(targets))
        for target in edges[node]:
            if target not in reached:
                reached.add(target)
                queue.append(target)
                if len(reached) > limit:
                    return None
    labels = {node: (lower.seen[node[0]], *(unit_seen[number][value] for number, value in enumerate(node[1:]))) for node in edges}
    return stuttered(list(edges), edges, labels)[0]
