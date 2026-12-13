"""Sentences that retell the events and values of a counterexample in the words of the text block."""

from .checks import Step, Witness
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
    return f"{owner_name(names, step.machine)} {event}" if step.machine else event


def chosen_text(names: Names, step: Step, korean: bool) -> str:
    parts = []
    for variable, value in step.chosen.items():
        parameter = base(variable)
        kind = names.parameter_types.get(chosen_variable(base(step.machine), step.event, parameter), "")
        shown = names.value_labels.get((kind, value)) or value
        title = names.show(kind) if kind else parameter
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


def narrate(witness: Witness, names: Names, language: str) -> str:
    """Retells a counterexample, or returns an empty text for one without events and values."""
    korean = language == "ko"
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
