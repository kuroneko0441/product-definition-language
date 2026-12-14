"""Sentences that retell the events and values of a counterexample in the words of the text block."""

from .checks import Order, Step, Witness
from .ground import chosen_variable
from .model import TIME_ACTOR
from .prose import Names, attach


def base(name: str) -> str:
    return name.rsplit(".", 1)[-1]


def split(name: str) -> tuple[str, str, str]:
    """Splits the variable of an instance into the instance, its entity, and the member, as expansion names them."""
    if "." not in name:
        return "", "", name
    instance, member = name.rsplit(".", 1)
    return instance, instance.rstrip("0123456789"), member


def owner_name(names: Names, name: str) -> str:
    """Names a machine or a field of an instance by the instance and the label of its declaration."""
    instance, entity, member = split(name)
    shown = names.field_labels.get((entity, member)) or names.show(member)
    return f"{instance} {shown}" if instance else shown


def value_name(names: Names, name: str, value: str) -> str:
    _, entity, member = split(name)
    kind = names.field_types.get((entity, member), "").removesuffix("?")
    return names.value_labels.get((kind, value)) or names.value(member, value)


def actor_name(names: Names, actor: str, korean: bool) -> str:
    if actor == TIME_ACTOR:
        return "시간 경과" if korean else "time"
    return names.show(actor)


def event_name(names: Names, step: Step) -> str:
    event = names.event_labels.get((base(step.machine), step.event)) or step.event
    if not step.machine:
        return event
    instance, _, member = split(step.machine)
    if event.startswith(names.show(member)):
        return f"{instance} {event}" if instance else event
    return f"{owner_name(names, step.machine)} {event}"


def chosen_text(names: Names, step: Step, korean: bool) -> str:
    parts = []
    for variable, value in step.chosen.items():
        parameter = base(variable)
        kind = names.parameter_types.get(chosen_variable(base(step.machine), step.event, parameter), "")
        if kind:
            title, shown = names.show(kind), names.value_labels.get((kind, value)) or value
        else:
            title, shown = owner_name(names, variable), value_name(names, variable, value)
        parts.append(f"{title} '{shown}'" if korean else f"{title} {shown}")
    return f" ({', '.join(parts)})" if parts else ""


def step_text(names: Names, step: Step, korean: bool) -> str:
    actors = (" 또는 " if korean else " or ").join(actor_name(names, actor, korean) for actor in step.actors)
    event = event_name(names, step)
    chosen = chosen_text(names, step, korean)
    if korean:
        return f"{actors}의 '{event}'{chosen}" if actors else f"'{event}'{chosen}"
    return f"{actors}: {event}{chosen}" if actors else f"{event}{chosen}"


def state_text(names: Names, assignment: dict[str, str], korean: bool) -> str:
    parts = []
    for variable, value in assignment.items():
        subject = owner_name(names, variable)
        shown = value_name(names, variable, value)
        parts.append(f"{attach(subject, '이', '가')} '{shown}'" if korean else f"{subject} is {shown}")
    return (", " if korean else " and ").join(parts)


def order_text(names: Names, order: Order, korean: bool) -> str:
    first, second = (step_text(names, step, korean) for step in order.steps)
    if korean:
        if order.outcome is None:
            result = f"{attach(second, '은', '는')} 처리되지 않는다"
        elif order.outcome:
            result = f"{state_text(names, order.outcome, korean)}인 상태가 된다"
        else:
            result = "상태가 변하지 않는다"
        return f"{first} 다음 {second} 순서이면 {result}."
    if order.outcome is None:
        return f"{first} then {second} refuses {second}."
    if order.outcome:
        return f"{first} then {second} ends with {state_text(names, order.outcome, korean)}."
    return f"{first} then {second} changes nothing."


def race_text(names: Names, witness: Witness, korean: bool) -> str:
    steps = [step_text(names, step, korean) for step in witness.steps] or witness.path
    first, second = (step_text(names, step, korean) for step in witness.orders[0].steps)
    orders = " ".join(order_text(names, order, korean) for order in witness.orders)
    if korean:
        where = f"{' → '.join(steps)} 순서로 진행한 뒤" if steps else "시작 상태에서"
        together = f"{attach(first, '과', '와')} {attach(second, '을', '를')} 함께 요청하면 처리 순서에 따라 결과가 상이하다."
        return f"{where} {together} {orders}"
    where = f"After {', then '.join(steps)}," if steps else "At the start,"
    return f"{where} {first} and {second} requested together end differently by order. {orders}"


def narrate_outcome(steps: list[Step], changes: dict[str, str], names: Names, language: str) -> str:
    """Retells a path with the values that it changes."""
    if changes:
        return narrate(Witness(changes, [], steps), names, language)
    korean = language == "ko"
    told = [step_text(names, step, korean) for step in steps]
    if korean:
        return f"{' → '.join(told)} 순서로 진행해도 상태가 변하지 않는다."
    return f"After {', then '.join(told)}, nothing changes."


def narrate_refusal(steps: list[Step], names: Names, language: str) -> str:
    """Retells a path whose last event the product definition refuses."""
    korean = language == "ko"
    *before, last = (step_text(names, step, korean) for step in steps)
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
    steps = [step_text(names, step, korean) for step in witness.steps] or witness.path
    state = state_text(names, witness.assignment, korean)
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
