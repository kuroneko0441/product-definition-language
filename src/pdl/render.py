"""Markdown rendering of a hole-free module."""

from collections.abc import Callable, Iterator

from .checks import (
    Finding,
    Index,
    achieved,
    base_type,
    checked_triples,
    guard_enums,
    row_entities,
    rule_matches,
    triple_outcomes,
    without_unread_imports,
)
from .ground import expand
from .model import (
    TIME_ACTOR,
    Assertion,
    Atom,
    Change,
    Design,
    ForAll,
    Formula,
    Handling,
    Implies,
    InSet,
    Link,
    Machine,
    Module,
    Not,
    Parameter,
    Premise,
    Reference,
    Reaction,
    Request,
    Term,
    Transition,
    is_number,
)
from .narrate import narrate
from .project import Definition, union
from .syntax import conjuncts
from .prose import (
    Names,
    attach,
    compared,
    english_condition,
    flattened,
    formula_text,
    has_final_consonant,
    korean_condition,
    labeled_formula,
    required_value,
    sentence,
    short_condition,
)

LEVEL_NAMES = {
    "ko": {"": "PoC 불가", "poc": "PoC 가능", "logical": "설계 검토 가능", "usable": "실사용 가능", "confirmed": "확정"},
    "en": {"": "below PoC", "poc": "PoC ready", "logical": "ready for design review", "usable": "usable", "confirmed": "confirmed"},
}

LEVEL_DESCRIPTIONS = {
    "ko": {
        "": "기획에 모순이나 빠진 정의 있음",
        "poc": "기획에 모순이나 빠진 정의 없음",
        "logical": "처리 누락이나 논리 오류 없음",
        "usable": "미정 사항을 모두 잠정 결정하고 근거를 남김",
        "confirmed": "잠정 결정을 현업이 모두 확인함",
    },
    "en": {
        "": "contradictions or missing definitions",
        "poc": "no contradictions or missing definitions",
        "logical": "no unhandled cases or logic errors",
        "usable": "every open question has a provisional decision with a source",
        "confirmed": "the business confirmed every provisional decision",
    },
}


def level_title(language: str, level: str) -> str:
    space = "" if language == "ko" else " "
    return f"{LEVEL_NAMES[language][level]}{space}({LEVEL_DESCRIPTIONS[language][level]})"

LABELS = {
    "ko": {
        "unverified": "확인이 필요한 가정",
        "unverified_note": "원문에 적혀 있지 않아 임시로 정한 내용이며, 현업 확인 전까지는 확정된 규칙이 아니다. 본문에서 이 가정에 기대는 줄에는 가정 표시를 붙였다.",
        "assumption": "가정",
        "open_item": "미결 있음",
        "open_items": "미결 항목",
        "appendix": "부록",
        "appendix_note": "아래는 개발자를 위한 정리이다.",
        "matrix_note": "조건부는 행 상태나 업로드 상태 같은 조건에 따라 허용 여부가 달라진다는 뜻이며, 조건은 위의 규칙 문장을 따른다.",
        "terms": "용어",
        "constants": "정해지지 않은 값의 범위",
        "cyclic": "끝나지 않고 처음 상태로 돌아가며 반복되는 흐름",
        "counter": "카운터",
        "instance": "건마다 따로 진행되는 대상",
        "fixed": "변하지 않음",
        "first_value": "처음 값",
        "update": "값 변경",
        "also_changes": "함께 변경",
        "changed_by": "다른 사건이 변경",
        "after": "제한 시간",
        "time_actor": "시간 경과",
        "stored": "저장값",
        "basic_types": "기본 자료형은 Text(글자), Int(정수), Decimal(소수), Money(금액), Bool(참 또는 거짓), Timestamp(시각), Duration(기간), Day(일), Week(주), Month(월)이다. 시간 값은 next(다음), before(이전), month_of(일이 속한 월)로 계산하고, 자료형 뒤의 물음표는 비어 있을 수 있음을, list는 여러 개를 뜻한다.",
        "formulas": "식",
        "draft": "초안",
        "draft_note": "이 문서는 구멍이 남은 상태의 초안이며, 아래 구멍이 모두 해소되어야 확정된 기획서가 된다.",
        "level": "기획 수준",
        "derivations": "상태 판정 규칙",
        "computed": "계산되는 값",
        "invariants": "항상 성립하는 조건",
        "premises": "전제",
        "fair": "할 수 있는 동안에는 결국 일어난다고 가정한 사건",
        "assertions": "검증한 성질",
        "screens": "화면",
        "design_opens": "여는 주체",
        "design_shows": "표시 항목",
        "design_triggers": "실행 이벤트",
        "design_item": "항목",
        "design_module": "정의한 모듈",
        "design_note": "설명",
        "enums": "열거형",
        "entities": "엔티티",
        "name": "이름",
        "key": "유일성 키",
        "fields": "필드",
        "values": "값",
        "passive": "권한 규칙을 두지 않은 엔티티",
        "rules": "권한 규칙",
        "matrix": "권한 요약",
        "machines": "업무 흐름",
        "scenarios": "시나리오",
        "laws": "시간 규칙",
        "effect": "구분",
        "actor": "주체",
        "action": "동작",
        "resource": "대상",
        "condition": "조건",
        "decision_table": "판정표",
        "next_state": "다음 상태",
        "holds": "성립",
        "fails": "불성립",
        "requires": "필요 항목",
        "why": "근거",
        "permit": "허용",
        "forbid": "금지",
        "conditional": "조건부",
        "state": "상태",
        "states": "상태",
        "event": "사건",
        "from": "출발",
        "to": "도착",
        "source": "출처",
        "races": "동시 요청",
        "provisional": "임시 값",
        "terminal": "끝",
        "initial": "처음",
        "ignore": "무시한다",
        "reject": "받아들이지 않는다",
        "accept": "받아들인다",
        "requests": "요청",
        "reactions": "가져온 사건의 반응",
        "reaction_note": "가져온 사건이 일어나는 단계에서 이 모듈의 상태를 함께 변경한다.",
        "applies": "함께 적용하는 사건",
        "request_else": "그 밖에는",
        "request_changes": "다음을 변경한다",
        "otherwise": "위에 적은 경우가 아니면 다음 사건은",
        "start": "시작",
        "events": "사건 순서",
        "expect": "기대 상태",
        "law": "규칙",
        "any": "조건 없음",
        "declarations": "주체와 동작",
        "permissions": "권한",
        "required_by": "필요한 곳",
        "granted_by": "부여하는 주체",
        "input": "입력",
        "with_none": "없음 포함",
        "chosen": "고른",
    },
    "en": {
        "unverified": "Assumptions that need confirmation",
        "unverified_note": "These items are not stated in the source and were decided provisionally. Lines that depend on them carry an assumption mark.",
        "assumption": "assumption",
        "open_item": "open item",
        "open_items": "Open items",
        "appendix": "Appendix",
        "appendix_note": "The tables below are for developers.",
        "matrix_note": "Conditional means the result depends on a condition stated in the rules above.",
        "terms": "Terms",
        "constants": "Ranges of undecided values",
        "cyclic": "A flow that never ends and returns to the initial state",
        "counter": "Counter",
        "instance": "One flow for each",
        "fixed": "fixed",
        "first_value": "starts as",
        "update": "sets",
        "also_changes": "also changes",
        "changed_by": "Changed by other events",
        "after": "time limit",
        "time_actor": "the passing of time",
        "stored": "Stored text",
        "basic_types": "Basic types are Text, Int, Decimal, Money, Bool, Timestamp, Duration, Day, Week, and Month.",
        "formulas": "Formulas",
        "draft": "Draft",
        "draft_note": "This document is a draft with open holes. It is not a final product definition until all holes below are resolved.",
        "level": "Definition level",
        "derivations": "Status rules",
        "computed": "Computed values",
        "invariants": "Invariants",
        "premises": "Premises",
        "fair": "Events assumed to happen while they stay possible",
        "assertions": "Verified properties",
        "screens": "Screens",
        "design_opens": "Opened by",
        "design_shows": "Shown items",
        "design_triggers": "Triggered events",
        "design_item": "Item",
        "design_module": "Defined in",
        "design_note": "Note",
        "enums": "Enumerations",
        "entities": "Entities",
        "name": "Name",
        "key": "Unique key",
        "fields": "Fields",
        "values": "Values",
        "passive": "Entities outside permission rules",
        "rules": "Permission rules",
        "matrix": "Permission summary",
        "machines": "Workflow",
        "scenarios": "Scenarios",
        "laws": "Time rules",
        "effect": "Effect",
        "actor": "Actor",
        "action": "Action",
        "resource": "Resource",
        "condition": "Condition",
        "decision_table": "Decision table",
        "next_state": "Next state",
        "holds": "yes",
        "fails": "no",
        "requires": "Requires",
        "why": "Rationale",
        "permit": "Permit",
        "forbid": "Forbid",
        "conditional": "Conditional",
        "state": "State",
        "states": "States",
        "event": "Event",
        "from": "From",
        "to": "To",
        "source": "Source",
        "races": "Concurrent requests",
        "provisional": "Provisional value",
        "terminal": "Terminal states",
        "initial": "Initial state",
        "ignore": "ignored",
        "reject": "rejected",
        "accept": "accepted",
        "requests": "Requests",
        "reactions": "Reactions to imported events",
        "reaction_note": "The step of the imported event also changes the states of this module.",
        "applies": "also applies",
        "request_else": "Otherwise",
        "request_changes": "changes",
        "otherwise": "Except for the cases above, these events are",
        "start": "Start",
        "events": "Event sequence",
        "expect": "Expected state",
        "law": "Rule",
        "any": "Any",
        "declarations": "Actors and actions",
        "permissions": "Permissions",
        "required_by": "Required by",
        "granted_by": "Granted by",
        "input": "Input of",
        "with_none": "or none",
        "chosen": "the chosen",
    },
}


MINIMUM_DUPLICATE_LENGTH = 12
# The findings whose subject is an unknown, which the draft names by its label.
UNKNOWN_KINDS = ("UNKNOWN_STRUCTURE", "UNKNOWN_VALUE", "MISSING_SOURCE", "UNVERIFIED")
# Words that the lexer of a Mermaid state diagram reads as keywords in any case, so that a state id cannot be one of them.
MERMAID_KEYWORDS = {
    "accdescr",
    "acctitle",
    "class",
    "classdef",
    "click",
    "default",
    "direction",
    "end",
    "hide",
    "href",
    "left",
    "note",
    "right",
    "scale",
    "state",
    "statediagram",
    "style",
}


def cell(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ") or "-"


def cited(citation: str, labels: dict[str, str]) -> list[str]:
    return [f"  - {labels['source']}: {citation}"] if citation else []


def dedupe_rationales(lines: list[str], labels: dict[str, str]) -> list[str]:
    prefix = f"  - {labels['why']}: "
    corpus = "\n".join(line for line in lines if not line.startswith("  - "))
    seen: set[str] = set()
    result = []
    for line in lines:
        if line.startswith(prefix):
            text = line.removeprefix(prefix)
            if (len(text) >= MINIMUM_DUPLICATE_LENGTH and text in corpus) or text in seen:
                continue
            seen.add(text)
        result.append(line)
    return result


def table(headers: list[str], rows: list[list[str]]) -> list[str]:
    lines = ["| " + " | ".join(headers) + " |", "|" + "---|" * len(headers)]
    lines += ["| " + " | ".join(cell(value) for value in row) + " |" for row in rows]
    return lines + [""]


def term_text(term: Term) -> str:
    if isinstance(term, Reference):
        return f"{term.entity}.{term.attribute}"
    return f"{term.function}({term_text(term.argument)})"


def owner_text(name: str, module: Module, names: Names, language: str) -> str:
    if name == TIME_ACTOR:
        return LABELS[language]["time_actor"]
    if not any(declaration.kind == "permission" and declaration.name == name for declaration in module.declarations):
        return names.show(name)
    if language == "ko":
        shown = names.show(name)
        return f"{attach(shown if shown.endswith('권한') else shown + ' 권한', '을', '를')} 가진 계정"
    return f"anyone holding {name}"


def render_declarations(module: Module, labels: dict[str, str], names: Names) -> list[str]:
    explained = [d for d in module.declarations if d.kind in ("actor", "external", "action") and d.why]
    if not explained:
        return []
    lines = [f"## {labels['declarations']}", ""]
    for declaration in explained:
        shown = names.show(declaration.name)
        lines.append(f"- {shown} ({declaration.name})" if shown != declaration.name else f"- {shown}")
        lines.append(f"  - {labels['why']}: {declaration.why}")
    return lines + [""]


def render_holders(module: Module, labels: dict[str, str], names: Names, language: str) -> list[str]:
    permissions = [declaration for declaration in module.declarations if declaration.kind == "permission"]
    if not permissions:
        return []
    lines = [f"## {labels['permissions']}", ""]
    for permission in permissions:
        lines.append(f"- {names.show(permission.name)}")
        if permission.why:
            lines.append(f"  - {labels['why']}: {permission.why}")
        places = []
        for machine in module.machines:
            if module.imported(machine.line):
                continue
            for event in machine.events:
                if any(event == t.event and permission.name in t.actors for t in (*machine.transitions, *machine.handlings)):
                    event_label = machine.event_labels.get(event) or event
                    places.append(f"{names.show(machine.name)}의 '{event_label}'" if language == "ko" else f"{machine.name}.{event}")
        for request in module.requests:
            if module.imported(request.line):
                continue
            if any(permission.name in item.actors for item in (*request.transitions, *request.handlings)):
                places.append(f"'{names.show(request.name)}'" if language == "ko" else request.name)
        places += [names.show(screen.name) for screen in module.screens if permission.name in screen.actors]
        grantors = [names.show(d.name) for d in module.declarations if permission.name in d.grants]
        if places:
            lines.append(f"  - {labels['required_by']}: {', '.join(places)}")
        if grantors:
            lines.append(f"  - {labels['granted_by']}: {', '.join(grantors)}")
    return lines + [""]


def render_views(module: Module, labels: dict[str, str], names: Names, language: str) -> list[str]:
    lines: list[str] = []
    for key, computed in (("derivations", False), ("computed", True)):
        group = [
            derivation
            for derivation in module.derivations
            if bool(derivation.type) == computed and not module.imported(derivation.line)
        ]
        if not group:
            continue
        lines += [f"## {labels[key]}", ""]
        for derivation in group:
            rows = row_entities(module, derivation.entity, derivation.source) or ["?"]
            mixed = derivation.mixed_label if language == "ko" and derivation.mixed_label else derivation.mixed
            note = assumption_text(derivation.assumes, module, labels)
            if derivation.type:
                sources = []
                for source in derivation.sources:
                    owner, _, attribute = source.partition(".")
                    shown = f"{names.show(owner)}의 {names.field(owner, attribute)}" if attribute else names.show(owner)
                    sources.append(shown if language == "ko" else source)
                if language == "ko":
                    kind = names.show(base_type(derivation.type)) + ("?" if derivation.type.endswith("?") else "")
                    lines.append(
                        f"- {attach(names.show(derivation.name), '은', '는')} {names.show(derivation.entity)}의 "
                        f"계산값({kind})이며 {', '.join(sources)}에서 계산한다.{note}"
                    )
                else:
                    lines.append(
                        f"- {derivation.name} of {derivation.entity} is a computed {derivation.type}"
                        f" from {', '.join(sources)}.{note}"
                    )
            elif language == "ko":
                lines.append(
                    f"- {attach(names.show(derivation.name), '은', '는')} {names.show(derivation.entity)}에 속한 "
                    f"{names.show(rows[0])}들의 {attach(names.show(derivation.source), '이', '가')} 모두 같으면 "
                    f"그 값이고, 서로 다르면 '{mixed}'이다.{note}"
                )
            else:
                lines.append(
                    f"- {derivation.name} of {derivation.entity} is the {derivation.source} shared by all its "
                    f"{rows[0]} records when they agree, and {mixed} when they differ.{note}"
                )
            if derivation.why:
                lines.append(f"  - {labels['why']}: {derivation.why}")
        lines.append("")
    if module.screens:
        lines += [f"## {labels['screens']}", ""]
        for screen in module.screens:
            items = []
            for item in screen.shows:
                if "." in item:
                    entity_name, attribute = item.split(".", 1)
                    shown = f"{names.show(entity_name)}의 {names.field(entity_name, attribute)}"
                    items.append(shown if language == "ko" else item)
                else:
                    items.append(names.show(item))
            note = assumption_text(screen.assumes, module, labels)
            if screen.actors:
                note = f" ({labels['actor']}: {', '.join(owner_text(a, module, names, language) for a in screen.actors)})" + note
            if language == "ko":
                joined = ", ".join(items[:-1] + [attach(items[-1], "을", "를")])
                lines.append(f"- {attach(names.show(screen.name), '은', '는')} {joined} 보여 준다.{note}")
            else:
                lines.append(f"- {names.show(screen.name)} shows {', '.join(items)}.{note}")
            if screen.why:
                lines.append(f"  - {labels['why']}: {screen.why}")
        lines.append("")
    return lines


def assumption_text(assumes: list[str], module: Module, labels: dict[str, str]) -> str:
    found = [unknown for name in assumes for unknown in module.unknowns if unknown.identifier == name]
    parts = []
    for flag, key in ((False, "assumption"), (True, "open_item")):
        shown = [
            unknown.attributes.get("label", unknown.identifier)
            for unknown in found
            if (unknown.attributes.get("open") == "yes") == flag
        ]
        if shown:
            parts.append(f" ({labels[key]}: {', '.join(shown)})")
    return "".join(parts)


def render_permissions(
    module: Module,
    index: Index,
    labels: dict[str, str],
    names: Names,
    language: str,
    summary: bool,
) -> list[str]:
    own = [rule for rule in module.rules if not module.imported(rule.line)]
    if not summary:
        if not own:
            return []
        lines = [f"## {labels['rules']}", ""]
        for rule in own:
            lines.append(f"- {sentence(rule, names, language)}{assumption_text(rule.assumes, module, labels)}")
            if rule.why:
                lines.append(f"  - {labels['why']}: {rule.why}")
            lines += cited(rule.citation, labels)
        lines.append("")
        return lines
    if not module.rules:
        return []
    # The document of the imported file that checks the same rules of a combination summarizes it.
    triples = [triple for triple in checked_triples(index) if triple not in module.settled]
    lines: list[str] = []
    if triples:
        lines += [f"### {labels['matrix']}", "", labels["matrix_note"], ""]
        for actor in sorted({triple[0] for triple in triples}):
            entries = []
            for _, action, resource in (triple for triple in triples if triple[0] == actor):
                outcomes = triple_outcomes(module, index, actor, action, resource)
                if outcomes is None:
                    matching = [rule for rule in module.rules if rule_matches(rule, actor, action, resource)]
                    effects = {frozenset({rule.effect}) for rule in matching}
                else:
                    effects = {frozenset(rule.effect for rule in outcome.rules) for outcome in outcomes}
                if effects == {frozenset({"permit"})}:
                    result = labels["permit"]
                elif effects == {frozenset({"forbid"})}:
                    result = labels["forbid"]
                else:
                    variables = sorted(
                        {
                            names.show(variable)
                            for rule in module.rules
                            if rule_matches(rule, actor, action, resource)
                            for variable in guard_enums(rule.conditions, index)
                        }
                    )
                    result = f"{labels['conditional']}({', '.join(variables)})"
                entries.append(f"{names.show(resource)} {names.show(action)} {result}")
            lines.append(f"- {names.show(actor)}: {', '.join(entries)}")
        lines.append("")
    return lines


def diagram_id(state: str) -> str:
    """Returns the id of a state in a Mermaid state diagram, which a word that the diagram lexer reads as a keyword cannot be."""
    return f"{state}_" if state.lower() in MERMAID_KEYWORDS else state


def allowed_states(conditions: list[Formula], path: str, states: list[str]) -> list[str]:
    """Returns the states of the machine at a path that the conditions of a clause let it start from."""
    allowed = list(states)
    for condition in flattened(conditions):
        negated = isinstance(condition, Not)
        inner = condition.operand if isinstance(condition, Not) else condition
        if getattr(inner, "left", None) != path:
            continue
        if isinstance(inner, InSet):
            allowed = [state for state in allowed if (state in inner.values) != negated]
        elif isinstance(inner, Atom) and inner.operator in ("=", "!="):
            allowed = [state for state in allowed if (state == inner.right) == (inner.operator == "=")]
    return allowed


def instance_guards(conditions: list[Formula], change: Change) -> list[Formula]:
    """Returns what the conditions of a clause require of each instance that its change sets. Only a condition over all instances of the change's variable whose premise is the change's condition counts."""
    guards: list[Formula] = []
    for condition in flattened(conditions):
        if not isinstance(condition, ForAll) or (condition.variable, condition.enum) != (change.variable, change.entity):
            continue
        body = condition.body
        if change.condition is None:
            guards.append(body)
        elif isinstance(body, Implies) and body.premise == change.condition:
            guards.append(body.conclusion)
    return guards


# The signs of left minus right that each comparison allows.
POSITIONS = {"<": {-1}, "<=": {-1, 0}, "=": {0}, "!=": {-1, 1}, ">": {1}, ">=": {0, 1}}


def value_set(comparison: tuple[Atom | InSet, bool], values: set[str]) -> tuple[bool, set[str]] | None:
    """Returns whether a comparison requires one of a set of values or excludes all of them, with that set, or None when it compares with no value of an enum."""
    inner, negated = comparison
    if isinstance(inner, InSet):
        return not negated, set(inner.values)
    if inner.operator in ("=", "!=") and inner.right in values:
        return inner.operator == "=", {inner.right}
    return None


def orderings_contradict(first: Atom, second: Atom) -> bool:
    if first.right == second.right:
        return not POSITIONS[first.operator] & POSITIONS[second.operator]
    if not (is_number(first.right) and is_number(second.right)):
        return False
    bounds = [float(first.right), float(second.right)]
    points = {bound + offset for bound in bounds for offset in (-1, -0.5, 0, 0.5, 1)}

    def holds(atom: Atom, point: float, bound: float) -> bool:
        return (point > bound) - (point < bound) in POSITIONS[atom.operator]

    return not any(holds(first, point, bounds[0]) and holds(second, point, bounds[1]) for point in points)


def contradicts(first: Formula, second: Formula, values: set[str]) -> bool:
    """Tells whether two conditions cannot hold together, as far as one negates the other or both compare one name with values."""
    if first == Not(second) or second == Not(first):
        return True
    one, other = compared(first), compared(second)
    if one is None or other is None or one[0].left != other[0].left:
        return False
    first_set, second_set = value_set(one, values), value_set(other, values)
    if first_set and second_set:
        (required, first_values), (also_required, second_values) = first_set, second_set
        if required and also_required:
            return not first_values & second_values
        return first_values <= second_values if required else also_required and second_values <= first_values
    if isinstance(one[0], Atom) and isinstance(other[0], Atom):
        return orderings_contradict(one[0], other[0])
    return False


def distinguishing(conditions: list[Formula], others: list[list[Formula]], values: set[str]) -> list[Formula]:
    """Returns conditions of a clause that contradict the other clauses, each time picking the one that rules out the most clauses left, and adds every condition that a clause lacks when no condition contradicts it."""
    chosen: set[int] = set()
    remaining = list(others)
    while remaining:
        excluded = [[other for other in remaining if any(contradicts(c, o, values) for o in other)] for c in conditions]
        best = max(range(len(conditions)), key=lambda position: len(excluded[position]), default=None)
        if best is None or not excluded[best]:
            break
        chosen.add(best)
        remaining = [other for other in remaining if other not in excluded[best]]
    for other in remaining:
        chosen |= {position for position, condition in enumerate(conditions) if condition not in other}
    return [condition for position, condition in enumerate(conditions) if position in chosen]


# The number of clauses of one event from one state from which the diagram names only the event and a decision table lists the clauses.
MINIMUM_TABLED_CLAUSES = 3


def decision_tables(machine: Machine) -> list[tuple[str, list[str], list[Transition]]]:
    """Returns the event, the source states, and the clauses of each decision table of a machine, sharing one table among sources whose clauses of the event differ only in the source."""
    groups: dict[tuple[str, str], list[Transition]] = {}
    for transition in machine.transitions:
        groups.setdefault((transition.source, transition.event), []).append(transition)
    tables: list[tuple[str, list[str], list[Transition]]] = []
    for (source, event), clauses in groups.items():
        if len(clauses) < MINIMUM_TABLED_CLAUSES:
            continue
        rows = [(flattened(clause.conditions), clause.target) for clause in clauses]
        shared = next(
            (sources for known, sources, first in tables
             if known == event and [(flattened(clause.conditions), clause.target) for clause in first] == rows),
            None,
        )
        if shared is None:
            tables.append((event, [source], clauses))
        else:
            shared.append(source)
    return tables


def decision_columns(rows: list[list[Formula]]) -> tuple[list[list[Formula]], list[str], list[Formula]]:
    """Returns the conditions of each row without those that every row has, the names that their comparisons read, and their other formulas without negation, each in order of first use."""
    kept = [[condition for condition in row if not all(condition in other for other in rows)] for row in rows]
    names: list[str] = []
    formulas: list[Formula] = []
    for condition in (condition for row in kept for condition in row):
        shown = compared(condition)
        if shown is not None:
            names += [] if shown[0].left in names else [shown[0].left]
            continue
        base = condition.operand if isinstance(condition, Not) else condition
        formulas += [] if base in formulas else [base]
    return kept, names, formulas


def render_machines(
    module: Module, labels: dict[str, str], names: Names, language: str
) -> list[str]:
    lines: list[str] = []
    machines = {machine.name: machine for machine in module.machines}
    requests = [request for request in module.requests if not module.imported(request.line)]
    reactions = [reaction for reaction in module.reactions if not module.imported(reaction.line)]

    def state_text(machine: Machine, state: str) -> str:
        return machine.state_labels.get(state) or state if language == "ko" else state

    def event_text(machine: Machine, event: str) -> str:
        return machine.event_labels.get(event) or event if language == "ko" else event

    def actor_text(actors: list[str]) -> str:
        shown = ", ".join(owner_text(a, module, names, language) for a in actors) or "-"
        return f" (주체: {shown})" if language == "ko" else f" (actor: {shown})"

    def inputs_text(event: str, parameters: list[Parameter]) -> str:
        space = "" if language == "ko" else " "
        shown = ", ".join(
            names.show(parameter.type.removesuffix("?")) + (f"{space}({labels['with_none']})" if parameter.type.endswith("?") else "")
            for parameter in parameters
        )
        return f"- {labels['event']} '{event}'의 {labels['input']}: {shown}" if language == "ko" else f"- {labels['input']} {event}: {shown}"

    def copied_text(names: Names, value: str, bound: dict[str, str]) -> str:
        """Returns the wording of a field whose value a change copies, where bound gives the entity of each name that starts a path."""
        if language != "ko":
            return value
        head, *members = value.split(".")
        entity = bound.get(head, "")
        parts = [] if head == "this" else [names.chosen.get(head, head)]
        for member in members:
            parts.append(names.field(entity, member))
            entity = names.field_types.get((entity, member), "").removesuffix("?")
        return "의 ".join(parts)

    def assigned_text(names: Names, path: str, value: str, copied: str) -> str:
        """Returns the wording of a change of a field that a path from an event input, a quantified variable, or no instance names."""
        if language != "ko":
            return f"{path} = {copied or names.chosen.get(value, value)}"
        walked = names.walk(path) if "." in path else None
        shown = "의 ".join(walked[0]) if walked else path if "." in path else names.show(path)
        return f"{shown} = {copied or names.value(path, value)}"

    def update_text(names: Names, machine: Machine, path: str, value: str) -> str:
        attribute = path.removeprefix("this.")
        copied = copied_text(names, value, {"this": machine.entity}) if "." in value else ""
        if attribute == path:
            return assigned_text(names, path, value, copied)
        kind = names.field_types.get((machine.entity, attribute), "").removesuffix("?")
        return f"{names.field(machine.entity, attribute)} = {copied or names.value(kind, value)}"

    def changed(path: str) -> str:
        """Returns the machine that a change sets, or an empty string for a field."""
        name = path.rpartition(".")[2]
        return name if name in machines and ("." in path or not machines[name].entity) else ""

    def change_text(names: Names, path: str, value: str) -> str:
        name = changed(path)
        owner = path.rpartition(".")[0]
        owner = "" if owner == "this" else owner
        if language == "ko":
            prefix = f"{names.show(owner)}의 " if owner else ""
            return f"{prefix}{names.show(name)} = {names.value(name, value)}"
        return f"{owner}.{name} = {value}" if owner else f"{name} = {value}"

    def every_text(names: Names, change: Change, entity: str = "") -> str:
        """Returns the wording of a change for every instance, where entity is the entity of this in the clause that holds the change."""
        member = change.path.partition(".")[2]
        bound = {"this": entity, change.variable: change.entity, **dict(change.others)}
        if member in machines:
            shown = f"{names.show(member)} = {names.value(member, change.value)}" if language == "ko" else f"{member} = {change.value}"
        else:
            kind = names.field_types.get((change.entity, member), "").removesuffix("?")
            value = copied_text(names, change.value, bound) if "." in change.value else names.value(kind, change.value)
            shown = f"{names.field(change.entity, member)} = {value}"
        if change.condition is None and not change.others and "." not in change.value:
            return f"모든 {names.show(change.entity)}: {shown}" if language == "ko" else f"every {change.entity}: {shown}"
        instances = [(change.entity, change.variable), *((other, name) for name, other in change.others)]
        if language == "ko":
            each = ", ".join(f"{names.show(kind)} {name}" for kind, name in instances)
            condition = "" if change.condition is None else f"{korean_condition(conjuncts(change.condition), names.within(bound))} "
            return f"{each}마다 {condition}{shown}"
        each = ", ".join(f"{kind} {name}" for kind, name in instances)
        condition = "" if change.condition is None else f" where {english_condition(conjuncts(change.condition), names)}"
        return f"every {each}{condition}: {shown}"

    def entering_changes(machine: Machine) -> Iterator[tuple[str, Transition, list[Formula], str, str]]:
        """Yields the clauses of other machines and requests that set a machine, with the owner, the conditions that hold before, the path the clause sets, and the value."""
        owners: list[tuple[str, Machine | Request | Reaction]] = [
            (other.name, other) for other in module.machines if other.name != machine.name and not module.imported(other.line)
        ]
        owners += [("", request) for request in requests]
        owners += [(reaction.machine, reaction) for reaction in reactions]
        for name, other in owners:
            for transition in other.clauses if isinstance(other, Reaction) else other.transitions:
                for path, value in transition.updates:
                    if changed(path) == machine.name:
                        yield name, transition, transition.conditions, path, value
                for change in transition.changes:
                    if change.path.partition(".")[2] == machine.name:
                        yield name, transition, instance_guards(transition.conditions, change), change.path, change.value

    def changer_text(name: str, event: str) -> str:
        if not name:
            return f"'{names.show(event)}'" if language == "ko" else event
        if language != "ko":
            return f"{name}.{event}"
        return f"{names.show(name)}의 '{event_text(machines[name], event) if name in machines else event}'"

    enum_values = {value for enum in module.enums for value in enum.values} | {state for other in module.machines for state in other.states}

    def apart_text(machine: Machine, transition: Transition, formulas: list[tuple[Formula, Names]]) -> str:
        """Returns the bracketed conditions that tell a clause apart from the clauses of its event that leave its state for another state, numbering each formula that is not a comparison in formulas."""
        others = [
            flattened(other.conditions)
            for other in machine.transitions
            if (other.source, other.event) == (transition.source, transition.event) and other.target != transition.target
        ]
        if not others:
            return ""
        event_names = names_of(machine, transition.event)
        parts = []
        for condition in distinguishing(flattened(transition.conditions), others, enum_values):
            short = short_condition(condition, event_names)
            if short is None:
                negated = isinstance(condition, Not)
                number = formula_number(condition.operand if isinstance(condition, Not) else condition, event_names, formulas)
                short = (f"{number} 아님" if language == "ko" else f"not {number}") if negated else number
            parts.append(short)
        return f" [{', '.join(parts)}]" if parts else ""

    def names_of(machine: Machine, event: str) -> Names:
        return names.choosing(machine.parameters.get(event, []), labels["chosen"]).within({"this": machine.entity})

    def formula_number(base: Formula, event_names: Names, formulas: list[tuple[Formula, Names]]) -> str:
        """Returns the numbered name of a formula that the list under the diagram defines, adding the formula to that list when it is new."""
        known = [formula for formula, _ in formulas]
        if base not in known:
            formulas.append((base, event_names))
            known.append(base)
        return f"{labels['condition']} {known.index(base) + 1}"

    def table_lines(machine: Machine, tables: list[tuple[str, list[str], list[Transition]]], formulas: list[tuple[Formula, Names]]) -> list[str]:
        """Returns each decision table with a column per name or formula that its clauses compare and a row per clause."""
        lines: list[str] = []
        for number, (event, sources, clauses) in enumerate(tables, 1):
            event_names = names_of(machine, event)
            rows, compared_names, row_formulas = decision_columns([flattened(clause.conditions) for clause in clauses])
            numbers = [formula_number(formula, event_names, formulas) for formula in row_formulas]
            cells = []
            for clause, conditions in zip(clauses, rows):
                shown = [compared(condition) for condition in conditions]
                row = [
                    ", ".join(required_value(*one, event_names) for one in shown if one is not None and one[0].left == name)
                    for name in compared_names
                ]
                for formula in row_formulas:
                    found = [condition == formula for condition in conditions if condition in (formula, Not(formula))]
                    row.append(", ".join(labels["holds"] if holds else labels["fails"] for holds in found))
                cells.append(row + [state_text(machine, clause.target)])
            title = f"{labels['decision_table']} {number}: "
            if language == "ko":
                title += f"{', '.join(quoted_state(machine, source) for source in sources)}에서 '{event_text(machine, event)}'"
            else:
                title += f"{event} in {', '.join(sources)}"
            headers = [event_names.show(name) for name in compared_names] + numbers + [labels["next_state"]]
            lines += [title, "", *table(headers, cells)]
        return lines

    def quoted_state(machine: Machine, state: str) -> str:
        return f"'{state_text(machine, state)}'"

    def arrow_lines(machine: Machine, formulas: list[tuple[Formula, Names]], tables: list[tuple[str, list[str], list[Transition]]]) -> list[str]:
        """Returns one arrow per pair of states, labeled with a line per clause that names its event and what tells it apart from the clauses of that event that lead elsewhere, or the decision table that lists the clause."""
        arrows: dict[tuple[str, str], list[str]] = {}
        tabled = {(source, event): number for number, (event, sources, _) in enumerate(tables, 1) for source in sources}

        def add(source: str, target: str, text: str) -> None:
            entries = arrows.setdefault((source, target), [])
            entries += [text] if text not in entries else []

        for transition in machine.transitions:
            number = tabled.get((transition.source, transition.event))
            if number is None:
                text = event_text(machine, transition.event) + apart_text(machine, transition, formulas)
            else:
                text = f"{event_text(machine, transition.event)} ({labels['decision_table']} {number})"
            add(transition.source, transition.target, text)
        for name, transition, guards, path, value in entering_changes(machine):
            for state in allowed_states(guards, path, machine.states):
                if state != value:
                    add(state, value, changer_text(name, transition.event))
        return [f"    {diagram_id(source)} --> {diagram_id(target)}: {'<br/>'.join(entries)}" for (source, target), entries in arrows.items()]

    for machine in module.machines:
        if module.imported(machine.line):
            continue
        title = machine.label if language == "ko" and machine.label else machine.name
        lines += [f"## {labels['machines']}: {title}", ""]
        if machine.why:
            lines += [machine.why, ""]
        lines += ["```mermaid", "stateDiagram-v2"]
        for state in machine.states:
            if state_text(machine, state) != state or diagram_id(state) != state:
                lines.append(f'    state "{state_text(machine, state)}" as {diagram_id(state)}')
        lines.append(f"    [*] --> {diagram_id(machine.initial)}")
        formulas: list[tuple[Formula, Names]] = []
        tables = decision_tables(machine)
        lines += arrow_lines(machine, formulas, tables)
        lines += [f"    {diagram_id(terminal)} --> [*]" for terminal in machine.terminals]
        lines += ["```", ""]
        lines += table_lines(machine, tables, formulas)
        if machine.state_stored:
            shown_states = [
                state_text(machine, s) + (f" [{labels['stored']}: {machine.state_stored[s]}]" if s in machine.state_stored else "")
                for s in machine.states
            ]
            lines.append(f"- {labels['states']}: {', '.join(shown_states)}")
        lines.append(f"- {labels['initial']}: {state_text(machine, machine.initial)}")
        if machine.terminals:
            lines.append(
                f"- {labels['terminal']}: {', '.join(state_text(machine, s) for s in machine.terminals)}"
            )
        if machine.cyclic:
            lines.append(f"- {labels['cyclic']}")
        if machine.entity:
            lines.append(f"- {labels['instance']}: {names.show(machine.entity)}")
        for counter, maximum in machine.counters.items():
            shown = machine.counter_labels.get(counter) if language == "ko" else None
            limit = names.show(machine.counter_bounds[counter]) if counter in machine.counter_bounds else maximum
            lines.append(f"- {labels['counter']}: {shown or counter} (0 ~ {limit})")
        entering: dict[tuple[str, str], list[str]] = {}
        for name, transition, _, _, value in entering_changes(machine):
            found = entering.setdefault((name, transition.event), [])
            found += [value] if value not in found else []
        for (name, event), values in entering.items():
            lines.append(
                f"- {labels['changed_by']}: {changer_text(name, event)} -> {', '.join(state_text(machine, value) for value in values)}"
            )
        lines += [
            f"- {labels['condition']} {position}: `{labeled_formula(formula, formula_names)}`"
            for position, (formula, formula_names) in enumerate(formulas, 1)
        ]
        for event in machine.events:
            note = machine.event_notes.get(event, "")
            citation = machine.event_citations.get(event, "")
            if note or citation:
                lines.append(f"- {labels['event']}: {event_text(machine, event)}")
                lines += [f"  - {labels['why']}: {note}"] if note else []
                lines += cited(citation, labels)
        lines += [
            inputs_text(event_text(machine, event), machine.parameters[event]) for event in machine.events if event in machine.parameters
        ]
        lines.append("")
        for transition in machine.transitions:
            event_names = names.choosing(machine.parameters.get(transition.event, []), labels["chosen"]).within({"this": machine.entity})
            source = state_text(machine, transition.source)
            target = state_text(machine, transition.target)
            event = event_text(machine, transition.event)
            actor = ", ".join(owner_text(a, module, names, language) for a in transition.actors) or "-"
            note = assumption_text(transition.assumes, module, labels)
            effects = ", ".join(
                (
                    f"{(machine.counter_labels.get(counter) if language == 'ko' else None) or counter} "
                    + (f"{amount}(으)로 되돌림" if operator == "=" and language == "ko" else
                       f"reset to {amount}" if operator == "=" else
                       f"+{amount}")
                )
                for counter, operator, amount in transition.effects
            )
            effects_note = f" ({labels['counter']}: {effects})" if effects else ""
            updates = ", ".join(
                update_text(event_names, machine, path, value) for path, value in transition.updates if not changed(path)
            )
            effects_note += f" ({labels['update']}: {updates})" if updates else ""
            others = [change_text(event_names, path, value) for path, value in transition.updates if changed(path)]
            others += [every_text(event_names, change, machine.entity) for change in transition.changes]
            effects_note += f" ({labels['also_changes']}: {', '.join(others)})" if others else ""
            applied = ", ".join(f"'{names.show(name)}'" for name in transition.applies)
            effects_note += f" ({labels['applies']}: {applied})" if applied else ""
            after_note = f" ({labels['after']}: {transition.after})" if transition.after else ""
            if language == "ko":
                subject = f"'{event}'" + ("이" if has_final_consonant(event) else "가")
                guard = korean_condition(transition.conditions, event_names) + " " if transition.conditions else ""
                lines.append(
                    f"- '{source}' 상태에서 {guard}{subject} 일어나면 '{target}' 상태가 된다. "
                    f"(주체: {actor}){after_note}{effects_note}{note}"
                )
            else:
                guard = f" when {english_condition(transition.conditions, event_names)}" if transition.conditions else ""
                lines.append(
                    f"- In {source}{guard}, {event} moves to {target}. (actor: {actor}){after_note}{effects_note}{note}"
                )
            if transition.why:
                lines.append(f"  - {labels['why']}: {transition.why}")
            lines += cited(transition.citation, labels)
        otherwise: dict[tuple[str, tuple[str, ...]], list[str]] = {}
        otherwise_assumes: dict[tuple[str, tuple[str, ...]], list[str]] = {}
        for handling in machine.handlings:
            event = event_text(machine, handling.event)
            if handling.state == "*" and not handling.conditions:
                group = (handling.kind, tuple(handling.actors))
                otherwise.setdefault(group, []).append(f"'{event}'")
                known = otherwise_assumes.setdefault(group, [])
                known.extend(name for name in handling.assumes if name not in known)
            else:
                state = "*" if handling.state == "*" else state_text(machine, handling.state)
                note = assumption_text(handling.assumes, module, labels)
                guard = ""
                if handling.conditions:
                    event_names = names.choosing(machine.parameters.get(handling.event, []), labels["chosen"]).within({"this": machine.entity})
                    guard = (
                        f" ({korean_condition(handling.conditions, event_names)})"
                        if language == "ko"
                        else f" (when {english_condition(handling.conditions, event_names)})"
                    )
                lines.append(f"- '{state}' + '{event}': {labels[handling.kind]}{guard}{note}")
                if handling.why:
                    lines.append(f"  - {labels['why']}: {handling.why}")
                lines += cited(handling.citation, labels)
        for (kind, actors), events in otherwise.items():
            note = assumption_text(otherwise_assumes[(kind, actors)], module, labels)
            if actors:
                note = actor_text(list(actors)) + note
            lines.append(f"- {labels['otherwise']} {labels[kind]}: {', '.join(events)}{note}")
            grouped = [
                handling
                for handling in machine.handlings
                if handling.kind == kind and tuple(handling.actors) == actors and handling.state == "*" and not handling.conditions
            ]
            lines += [f"  - {labels['why']}: {handling.why}" for handling in grouped if handling.why]
            for citation in dict.fromkeys(handling.citation for handling in grouped):
                lines += cited(citation, labels)
        lines.append("")
    def given_text(parameters: list[Parameter], arguments: list[list[str]], position: int) -> str:
        values = arguments[position] if position < len(arguments) else []
        kinds = [parameter.type.removesuffix("?") for parameter in parameters] + [""] * len(values)
        return f"({', '.join(names.value(kind, value) for kind, value in zip(kinds, values))})" if values else ""

    for scenario in module.scenarios:
        machine = machines.get(scenario.machine)
        if machine is None:
            continue
        events = ", ".join(
            event_text(machine, e) + given_text(machine.parameters.get(e, []), scenario.arguments, position)
            for position, e in enumerate(scenario.events)
        )
        lines += [
            f"### {labels['scenarios']}: {scenario.name}",
            "",
            f"- {labels['start']}: {state_text(machine, scenario.start)}",
            f"- {labels['events']}: {events}",
            f"- {labels['expect']}: {state_text(machine, scenario.expect)}",
            "",
        ]

    def joint_states(states: dict[str, str]) -> str:
        return ", ".join(
            f"{names.show(name)} = {state_text(machines[name], state) if name in machines else state}"
            for name, state in states.items()
        )

    requested = {request.name: request for request in module.requests}
    for scenario in module.joint_scenarios:
        shown_events = ", ".join(
            (f"{names.show(name)}: {event_text(machines[name], event) if name in machines else event}" if name else names.show(event))
            + given_text(
                machines[name].parameters.get(event, []) if name in machines else requested[event].parameters if event in requested else [],
                scenario.arguments,
                position,
            )
            for position, (name, event) in enumerate(scenario.events)
        )
        lines += [
            f"### {labels['scenarios']}: {scenario.name}",
            "",
            f"- {labels['start']}: {joint_states(scenario.start)}",
            f"- {labels['events']}: {shown_events}",
            f"- {labels['expect']}: {joint_states(scenario.expect)}",
            "",
        ]

    def request_sentence(request: Request, item: Transition | Handling) -> str:
        otherwise = isinstance(item, Handling) and not item.conditions
        event_names = names.choosing(request.parameters, labels["chosen"])
        if isinstance(item, Transition):
            changes = [
                change_text(event_names, path, value)
                if changed(path)
                else assigned_text(event_names, path, value, copied_text(event_names, value, {}) if "." in value else "")
                for path, value in item.updates
            ]
            changes += [every_text(event_names, change) for change in item.changes]
            changes += [f"{labels['applies']} '{names.show(name)}'" for name in item.applies]
            joiner = ": " if language == "ko" else " "
            outcome = f"{labels['request_changes']}{joiner}{', '.join(changes)}" if changes else labels["accept"]
            after_note = f" ({labels['after']}: {item.after})" if item.after else ""
            notes = actor_text(item.actors) + after_note
        else:
            changes = []
            outcome = labels[item.kind]
            notes = actor_text(item.actors) if item.kind == "accept" else ""
        notes += assumption_text(item.assumes, module, labels)
        if otherwise:
            guard = labels["request_else"] + (" " if language == "ko" else ", ")
        elif item.conditions and language == "ko":
            guard = korean_condition(item.conditions, event_names) + " "
        elif item.conditions:
            guard = f"When {english_condition(item.conditions, event_names)}, "
        else:
            guard = ""
        if language == "ko":
            return f"- {guard}{outcome}.{notes}"
        body = f"{request.name} {outcome}" if changes else f"{request.name} is {outcome}"
        return f"- {guard}{body}.{notes}"

    if requests:
        lines += [f"## {labels['requests']}", ""]
    for request in requests:
        lines += [f"### {request.label if language == 'ko' and request.label else request.name}", ""]
        if request.why:
            lines += [request.why, ""]
        if request.citation:
            lines += [f"{labels['source']}: {request.citation}", ""]
        if request.parameters:
            lines.append(inputs_text(names.show(request.name), request.parameters))
        for item in sorted([*request.transitions, *request.handlings], key=lambda item: item.line):
            lines.append(request_sentence(request, item))
            if item.why:
                lines.append(f"  - {labels['why']}: {item.why}")
            lines += cited(item.citation, labels)
        lines.append("")
    lines += reaction_lines(module, reactions, labels, names, language, change_text, every_text, changer_text, changed, assigned_text)
    return lines


def reaction_lines(
    module: Module,
    reactions: list[Reaction],
    labels: dict[str, str],
    names: Names,
    language: str,
    change_text: Callable[[Names, str, str], str],
    every_text: Callable[[Names, Change, str], str],
    changer_text: Callable[[str, str], str],
    changed: Callable[[str], str],
    assigned_text: Callable[[Names, str, str, str], str],
) -> list[str]:
    """Returns the section that lists, for each imported event that the module answers, the changes that its step adds."""
    if not reactions:
        return []
    machines = {machine.name: machine for machine in module.machines}
    requests = {request.name: request for request in module.requests}
    lines = [f"## {labels['reactions']}", "", labels["reaction_note"], ""]
    for reaction in reactions:
        cause = machines.get(reaction.machine)
        parameters = cause.parameters.get(reaction.event, []) if cause else requests[reaction.event].parameters if reaction.event in requests else []
        event_names = names.choosing(parameters, labels["chosen"]).within({"this": cause.entity if cause else ""})
        lines += [f"### {changer_text(reaction.machine, reaction.event)}", ""]
        for clause in reaction.clauses:
            changes = [
                change_text(event_names, path, value) if changed(path) else assigned_text(event_names, path, value, "")
                for path, value in clause.updates
            ]
            changes += [every_text(event_names, change, cause.entity if cause else "") for change in clause.changes]
            joiner = ": " if language == "ko" else " "
            outcome = f"{labels['request_changes']}{joiner}{', '.join(changes)}"
            if clause.conditions and language == "ko":
                guard = korean_condition(clause.conditions, event_names) + " "
            elif clause.conditions:
                guard = f"When {english_condition(clause.conditions, event_names)}, it "
            else:
                guard = "" if language == "ko" else "It "
            lines.append(f"- {guard}{outcome}.{assumption_text(clause.assumes, module, labels)}")
            if clause.why:
                lines.append(f"  - {labels['why']}: {clause.why}")
            lines += cited(clause.citation, labels)
        lines.append("")
    return lines


def defining_module(link: Link, modules: list[Module]) -> Module | None:
    """Find the module that defines what a link names, which for a field is the module whose slice holds it."""
    owner, _, member = link.path.partition(".")
    for module in modules:
        own = any(name == owner and module.locate(line)[0] is None for _, name, line in module.definitions)
        whole = link.kind != "shows" or not member
        if own and (whole or any(e.name == owner and member in dict(e.fields) for e in module.entities)):
            return module
    return None


def link_text(link: Link, merged: Module, names: Names, language: str) -> str:
    owner, _, member = link.path.partition(".")
    if link.kind == "opens":
        return owner_text(owner, merged, names, language)
    if language != "ko" or not member:
        return names.show(link.path)
    if link.kind == "shows":
        return f"{names.show(owner)}의 {names.field(owner, member)}"
    machine = next((machine for machine in merged.machines if machine.name == owner), None)
    return f"{names.show(owner)}의 '{machine.event_labels.get(member) or member if machine else member}'"


def render_design(design: Design, definition: Definition, findings: list[Finding], language: str = "ko", draft: bool = False) -> str:
    """Render a design file, reading the names it links to from the other files of its product definition."""
    labels = LABELS[language]
    modules = [module for _, module in definition.modules]
    merged = union(modules)
    names = Names(merged, language)
    lines = [f"# {design.label if language == 'ko' and design.label else design.name}", ""]
    if draft:
        lines += [f"## {labels['draft']}", "", labels["draft_note"], ""]
        lines += [f"- {finding.kind}: {finding.message}" for finding in findings if finding.blocking]
        lines.append("")
    for screen in design.screens:
        shown = f"{screen.label} ({screen.name})" if language == "ko" and screen.label else screen.name
        lines += [f"## {shown}", ""]
        note = (screen.note + assumption_text(screen.assumes, merged, labels)).strip()
        if note:
            lines += [note, ""]
        for kind in ("opens", "shows", "triggers"):
            rows = []
            for link in screen.links:
                if link.kind == kind:
                    source = defining_module(link, modules)
                    origin = (source.label if language == "ko" and source.label else source.name) if source else ""
                    rows.append([link_text(link, merged, names, language), origin, link.note])
            if rows:
                lines += [f"### {labels[f'design_{kind}']}", ""]
                lines += table([labels["design_item"], labels["design_module"], labels["design_note"]], rows)
    return "\n".join(lines).rstrip() + "\n"


def render(module: Module, findings: list[Finding], language: str = "ko", draft: bool = False) -> str:
    labels = LABELS[language]
    whole = module
    module = without_unread_imports(module)
    expanded, _ = expand(module)
    index = Index(expanded)
    names = Names(module, language)
    if language == "ko":
        # A define can compute from an imported machine that no rule of the module reads, which still reads by its label.
        for machine in whole.machines:
            if machine.label:
                names.labels.setdefault(machine.name, machine.label)

    def titled(name: str) -> str:
        return f"{names.show(name)} ({name})" if names.show(name) != name else name

    title = module.label if language == "ko" and module.label else module.name
    level = achieved([finding.level for finding in findings])
    lines = [f"# {title}", "", f"{labels['level']}: {level_title(language, level)}", ""]
    if draft:
        lines += [f"## {labels['draft']}", "", labels["draft_note"], ""]
        unknown_labels = {u.identifier: u.attributes["label"] for u in module.unknowns if "label" in u.attributes}
        for finding in findings:
            if not finding.blocking:
                continue
            message = finding.message
            label = unknown_labels.get(finding.subject[0]) if language == "ko" and finding.subject else None
            if label and finding.kind in UNKNOWN_KINDS:
                identifier = finding.subject[0]
                message = message.replace(f"{identifier} ({label})", label).replace(identifier, label)
            lines.append(f"- {finding.kind}: {message}")
            narrative = narrate(finding.witness, names, language) if finding.witness else ""
            if narrative:
                lines.append(f"  - {narrative}")
        lines.append("")
    reported = {f.subject[0] for f in findings if f.kind in ("UNVERIFIED", "UNKNOWN_VALUE") and f.subject}
    pending = [
        u
        for u in module.unknowns
        if u.policy == "value" and u.attributes.get("verified") != "yes" and u.identifier in reported
    ]
    for heading, note, flag in (("unverified", labels["unverified_note"], False), ("open_items", "", True)):
        rows = [
            [
                u.attributes.get("label", u.identifier),
                u.attributes.get("provisional", ""),
                u.attributes.get("source", ""),
            ]
            for u in pending
            if (u.attributes.get("open") == "yes") == flag
        ]
        if rows:
            lines += [f"## {labels[heading]}", ""] + ([note, ""] if note else [])
            lines += table([labels["name"], labels["provisional"], labels["source"]], rows)
    if module.terms:
        lines += [f"## {labels['terms']}", ""]
        lines += [f"- {names.show(term.name)}: {term.why}" for term in module.terms]
        lines.append("")
    if module.constants:
        lines += [f"## {labels['constants']}", ""]
        for constant in module.constants:
            shown = constant.label if language == "ko" and constant.label else constant.name
            note = assumption_text(constant.assumes, module, labels)
            lines.append(f"- {shown}: {constant.low} ~ {constant.high}{note}")
            if constant.why:
                lines.append(f"  - {labels['why']}: {constant.why}")
        lines.append("")
    if module.laws:
        lines += [f"## {labels['laws']}", ""]
        for law in module.laws:
            lines.append(f"- {law.why or law.identifier}{assumption_text(law.assumes, module, labels)}")
            lines += cited(law.citation, labels)
        lines.append("")
    lines += render_machines(module, labels, names, language)
    lines += render_permissions(module, index, labels, names, language, summary=False)
    lines += render_views(module, labels, names, language)
    lines += render_declarations(module, labels, names)
    lines += render_holders(module, labels, names, language)
    if module.invariants:
        lines += [f"## {labels['invariants']}", ""]
        for invariant in module.invariants:
            lines.append(f"- {invariant.why or invariant.name}{assumption_text(invariant.assumes, module, labels)}")
            lines += cited(invariant.citation, labels)
        lines.append("")
    races = list(
        dict.fromkeys(narrate(finding.witness, names, language) for finding in findings if finding.kind == "RACE" and finding.witness)
    )
    if races:
        lines += [f"## {labels['races']}", ""] + [f"- {race}" for race in races] + [""]
    machines = {machine.name: machine for machine in module.machines}
    fair = [
        f"{names.show(machine)}: {machines[machine].event_labels.get(event) or event if language == 'ko' else event}"
        + assumption_text(assumes, module, labels)
        for _, machine, event, assumes in module.fair
        if machine in machines
    ]
    premises = [premise for premise in module.premises if not module.imported(premise.line)]
    def stated(item: Premise | Assertion) -> list[str]:
        return [f"- {item.why or item.name}{assumption_text(item.assumes, module, labels)}", *cited(item.citation, labels)]

    for key, items in (
        ("premises", [line for item in premises for line in stated(item)]),
        ("fair", [f"- {item}" for item in fair]),
        ("assertions", [line for item in module.assertions for line in stated(item)]),
    ):
        if items:
            lines += [f"## {labels[key]}", "", *items, ""]
    appendix = []
    formulas = (
        [
            f"- {law.identifier}: `{term_text(law.left)} {law.operator} {term_text(law.right)}`"
            for law in module.laws
        ]
        + [f"- {item.name}({', '.join(item.parameters)}): `{formula_text(item.formula)}`" for item in module.predicates]
        + [f"- {item.name}({', '.join(item.parameters)}): `{item.path}`" for item in module.functions]
        + [f"- {item.name}: `{formula_text(item.formula)}`" for item in (*module.invariants, *premises)]
        + [
            f"- {item.target}: `{'; '.join(f'{formula_text(formula)} ⇒ {value}' for formula, value in item.cases)}; else {item.otherwise}`"
            for item in module.bindings
            if not module.imported(item.line)
        ]
        + [
            f"- {item.name}: `{'' if item.mode == 'start' else item.mode + ' '}{formula_text(item.formula)}`"
            for item in module.assertions
        ]
    )
    if formulas:
        appendix += [f"### {labels['formulas']}", ""] + formulas + [""]
    if module.enums:
        appendix += [f"### {labels['enums']}", ""]
        appendix += table(
            [labels["name"], labels["values"], labels["why"]],
            [
                [
                    titled(e.name),
                    ", ".join(
                        (f"{v} ({e.value_labels[v]})" if v in e.value_labels else v)
                        + (f" [{labels['stored']}: {e.stored[v]}]" if v in e.stored else "")
                        for v in e.values
                    ),
                    e.why,
                ]
                for e in module.enums
            ],
        )
    referenced = {t.removesuffix("?").removeprefix("list ") for e in module.entities for _, t in e.fields}
    described = [e for e in module.entities if e.fields or e.name in referenced]
    if described:
        appendix += [f"### {labels['entities']}", ""]
        appendix += table(
            [labels["name"], labels["key"], labels["fields"], labels["why"]],
            [
                [
                    titled(e.name),
                    ", ".join(e.key),
                    "<br>".join(
                        (f"{n} ({e.field_labels[n]})" if n in e.field_labels else n)
                        + f": {t}"
                        + (f" [{labels['fixed']}]" if n in e.fixed else "")
                        + (f" [{labels['first_value']}: {e.starts[n]}]" if n in e.starts else "")
                        + (f" - {e.field_notes[n]}" if n in e.field_notes else "")
                        for n, t in e.fields
                    ),
                    e.why,
                ]
                for e in described
            ],
        )
    appendix += render_permissions(expanded, index, labels, names, language, summary=True)
    if appendix:
        lines += [f"## {labels['appendix']}", "", labels["appendix_note"], labels["basic_types"], ""] + appendix
    return "\n".join(dedupe_rationales(lines, labels)).rstrip() + "\n"
