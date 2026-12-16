"""Sentences that retell the events and values of a counterexample in the words of the text block."""

from collections.abc import Iterable

from .checks import Order, Step, Witness
from .ground import chosen_variable
from .model import TIME_ACTOR
from .prose import Names, attach

DIGITS = "0123456789"


def base(name: str) -> str:
    return name.rsplit(".", 1)[-1]


def split(name: str) -> tuple[str, str, str]:
    """Splits the variable of an instance into the instance, its entity, and the member, as expansion names them."""
    if "." not in name:
        return "", "", name
    instance, member = name.rsplit(".", 1)
    return instance, instance.rstrip(DIGITS), member


def mentions(steps: Iterable[Step], values: Iterable[dict[str, str]], chosen: bool = True) -> list[str]:
    """Lists the variables and values that a retelling names, from which it tells the instances apart."""
    named = []
    for step in steps:
        named += [step.machine, *step.chosen, *step.chosen.values()] if chosen else [step.machine]
    for assignment in values:
        named += [*assignment, *assignment.values()]
    return named


class Teller:
    """Retells steps and values, numbering the instances of an entity only when the retelling names several of them."""

    def __init__(self, names: Names, korean: bool, named: list[str]):
        self.names = names
        self.korean = korean
        found: dict[str, set[str]] = {}
        for name in named:
            instance = self.instance_of(name)
            if instance:
                found.setdefault(instance.rstrip(DIGITS), set()).add(instance)
        self.instances = {
            instance: f"{names.show(entity)} {instance.removeprefix(entity)}" if len(instances) > 1 else ""
            for entity, instances in found.items()
            for instance in instances
        }

    def instance_of(self, name: str) -> str:
        """Returns the instance that a variable belongs to or that a value names, or an empty string."""
        if "." in name:
            return split(name)[0]
        entity = name.rstrip(DIGITS)
        return name if entity != name and entity in self.names.entities else ""

    def owner(self, name: str) -> str:
        """Names a machine or a field of an instance by the label of its declaration, after the number of the instance when it needs one."""
        instance, entity, member = split(name)
        shown = self.names.field_labels.get((entity, member)) or self.names.show(member)
        prefix = self.instances.get(instance, instance)
        return f"{prefix} {shown}" if prefix else shown

    def value(self, name: str, value: str) -> str:
        if self.instance_of(value) and "." not in value:
            return self.instances.get(value) or self.names.show(value.rstrip(DIGITS))
        _, entity, member = split(name)
        kind = self.names.field_types.get((entity, member), "").removesuffix("?")
        return self.names.value_labels.get((kind, value)) or self.names.value(member, value)

    def actor(self, actor: str) -> str:
        if actor == TIME_ACTOR:
            return "시간 경과" if self.korean else "time"
        return self.names.show(actor)

    def event(self, step: Step) -> str:
        """Names an event by its label, with its machine when another event reads the same and with its instance when it needs a number."""
        label = self.names.event(base(step.machine), step.event)
        if not step.machine:
            return label
        instance, _, member = split(step.machine)
        prefix = self.instances.get(instance, instance)
        if self.names.shared(label) and not label.startswith(self.names.show(member)):
            return f"{self.owner(step.machine)} {label}"
        return f"{prefix} {label}" if prefix else label

    def chosen(self, step: Step) -> str:
        parts = []
        for variable, value in step.chosen.items():
            parameter = base(variable)
            kind = self.names.parameter_types.get(chosen_variable(base(step.machine), step.event, parameter), "")
            if kind in self.names.entities:
                title, shown = self.names.show(kind), self.value("", value)
            elif kind:
                title, shown = self.names.show(kind), self.names.value_labels.get((kind, value)) or value
            else:
                title, shown = self.owner(variable), self.value(variable, value)
            parts.append(f"{title} '{shown}'" if self.korean else f"{title} {shown}")
        return f" ({', '.join(parts)})" if parts else ""

    def step(self, step: Step, values: bool = True) -> str:
        actors = (" 또는 " if self.korean else " or ").join(self.actor(actor) for actor in step.actors)
        event = self.event(step)
        chosen = self.chosen(step) if values else ""
        if self.korean:
            return f"{actors}의 '{event}'{chosen}" if actors else f"'{event}'{chosen}"
        return f"{actors}: {event}{chosen}" if actors else f"{event}{chosen}"

    def quoted(self, step: Step) -> str:
        return f"'{self.event(step)}'" if self.korean else self.event(step)

    def state(self, assignment: dict[str, str]) -> str:
        parts = []
        for variable, value in assignment.items():
            subject = self.owner(variable)
            shown = self.value(variable, value)
            parts.append(f"{attach(subject, '이', '가')} '{shown}'" if self.korean else f"{subject} is {shown}")
        return (", " if self.korean else " and ").join(parts)


def differing(witness: Witness) -> list[str]:
    """Lists the values on which the two orders of a race end differently, when both orders apply their second event."""
    ends = [order.outcome for order in witness.orders]
    if any(end is None for end in ends):
        return []
    names = [name for end in ends if end is not None for name in end]
    return [
        name
        for name in dict.fromkeys(names)
        if len({(end or {}).get(name, witness.assignment.get(name)) for end in ends}) > 1
    ]


def order_text(teller: Teller, witness: Witness, order: Order, short: dict[int, str]) -> str:
    first, second = (short[witness.orders[0].steps.index(step)] for step in order.steps)
    korean = teller.korean
    if order.outcome is None:
        if korean:
            return f"{attach(first, '을', '를')} 먼저 처리하면 {attach(second, '은', '는')} 처리되지 않는다."
        return f"With {first} first, {second} is refused."
    shown = differing(witness) or list(order.outcome)
    ended = {name: order.outcome.get(name, witness.assignment.get(name, "")) for name in shown}
    if korean:
        result = f"{teller.state(ended)}인 상태가 된다" if ended else "상태가 변하지 않는다"
        return f"{attach(first, '을', '를')} 먼저 처리하면 {result}."
    result = f"ends with {teller.state(ended)}" if ended else "changes nothing"
    return f"With {first} first, the order {result}."


def race_text(names: Names, witness: Witness, korean: bool) -> str:
    """Retells a race as the two events that arrive together and the result of each order, leaving out the values that their guards read."""
    kept = differing(witness)
    ends = [{name: value for name, value in (order.outcome or {}).items() if not kept or name in kept} for order in witness.orders]
    teller = Teller(names, korean, mentions([*witness.steps, *witness.orders[0].steps], ends, chosen=False))
    path = [teller.quoted(step) for step in witness.steps] or witness.path
    steps = witness.orders[0].steps
    full = [teller.step(step, values=False) for step in steps]
    quoted = [teller.quoted(step) for step in steps]
    short = dict(enumerate(full if quoted[0] == quoted[1] else quoted))
    if all(order.outcome is None for order in witness.orders):
        results = ["먼저 처리한 요청만 처리된다." if korean else "Only the request processed first takes effect."]
    else:
        results = [order_text(teller, witness, order, short) for order in witness.orders]
    if korean:
        where = f"{' → '.join(path)} 뒤에" if path else "시작 상태에서"
        together = f"{attach(full[0], '과', '와')} {attach(full[1], '을', '를')} 함께 요청하면"
        if len(results) == 1:
            return f"{where} {together} {results[0]}"
        return f"{where} {together} 처리 순서에 따라 결과가 상이하다. {' '.join(results)}"
    where = f"After {', then '.join(path)}," if path else "At the start,"
    together = f"{full[0]} and {full[1]} requested together"
    if len(results) == 1:
        return f"{where} {together}: {results[0]}"
    return f"{where} {together} end differently by order. {' '.join(results)}"


def narrate_outcome(steps: list[Step], changes: dict[str, str], names: Names, language: str) -> str:
    """Retells a path with the values that it changes."""
    if changes:
        return narrate(Witness(changes, [], steps), names, language)
    korean = language == "ko"
    teller = Teller(names, korean, mentions(steps, []))
    told = [teller.step(step) for step in steps]
    if korean:
        return f"{' → '.join(told)} 순서로 진행해도 상태가 변하지 않는다."
    return f"After {', then '.join(told)}, nothing changes."


def narrate_refusal(steps: list[Step], names: Names, language: str) -> str:
    """Retells a path whose last event the product definition refuses."""
    korean = language == "ko"
    teller = Teller(names, korean, mentions(steps, []))
    *before, last = (teller.step(step) for step in steps)
    if korean:
        where = f"{' → '.join(before)} 순서로 진행한 뒤" if before else "시작 상태에서"
        return f"{where} {attach(last, '을', '를')} 요청하면 처리되지 않는다."
    where = f"After {', then '.join(before)}," if before else "At the start,"
    return f"{where} {last} is refused."


def narrate(witness: Witness, names: Names, language: str) -> str:
    """Retells a counterexample, or returns an empty text for one without events and values."""
    korean = language == "ko"
    if witness.orders:
        return race_text(names, witness, korean)
    teller = Teller(names, korean, mentions(witness.steps, [witness.assignment]))
    steps = [teller.step(step) for step in witness.steps] or witness.path
    state = teller.state(witness.assignment)
    if korean:
        if steps and state:
            return f"{' → '.join(steps)} 순서로 진행하면 {state}인 상태가 된다."
        if steps:
            return f"{' → '.join(steps)} 순서로 진행하면 이 상태에 도달한다."
        return f"{state}인 경우이다." if state else ""
    if steps and state:
        return f"After {', then '.join(steps)}, {state}."
    if steps:
        return f"The state is reached after {', then '.join(steps)}."
    return f"When {state}." if state else ""
