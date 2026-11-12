"""Cross-module consistency check for the modules of one plan."""

from dataclasses import dataclass, field, replace
from pathlib import Path

from .model import Design, EntityDefinition, Module
from .syntax import UNKNOWN_FLAGS, PdlSyntaxError, parse

UNKNOWN_COMPARED = ("provisional", "verified", "open")


@dataclass
class Plan:
    modules: list[tuple[Path, Module]] = field(default_factory=list)
    designs: list[tuple[Path, Design]] = field(default_factory=list)
    errors: list[PdlSyntaxError] = field(default_factory=list)
    unreadable: list[tuple[Path, Exception]] = field(default_factory=list)


def load(files: list[Path]) -> Plan:
    plan = Plan()
    for path in files:
        try:
            parsed = parse(path.read_text(encoding="utf-8"), path)
        except PdlSyntaxError as error:
            error.path = error.path or path
            plan.errors.append(error)
        except (OSError, UnicodeDecodeError) as error:
            plan.unreadable.append((path, error))
        else:
            if isinstance(parsed, Design):
                plan.designs.append((path, parsed))
            else:
                plan.modules.append((path, parsed))
    return plan


def beside(source: Path) -> Plan:
    """Load the other files of the plan that the given file belongs to."""
    return load([path for path in sorted(source.parent.glob("*.pdl")) if path.resolve() != source.resolve()])


def union(modules: list[Module]) -> Module:
    """Merge the definitions that a design file can name, joining the slices of each entity."""
    merged = Module(name="")
    slices: dict[str, EntityDefinition] = {}
    for module in modules:
        merged.terms += module.terms
        merged.enums += module.enums
        merged.constants += module.constants
        merged.declarations += module.declarations
        merged.derivations += module.derivations
        merged.machines += module.machines
        merged.unknowns += module.unknowns
        for entity in module.entities:
            whole = slices.get(entity.name)
            if whole is None:
                whole = replace(entity, fields=list(entity.fields), field_labels=dict(entity.field_labels))
                slices[entity.name] = whole
                merged.entities.append(whole)
                continue
            whole.fields += [item for item in entity.fields if item[0] not in dict(whole.fields)]
            whole.field_labels = {**entity.field_labels, **whole.field_labels}
            whole.label = whole.label or entity.label
    return merged


@dataclass
class Entry:
    path: Path
    line: int
    category: str
    signature: tuple
    label: str


@dataclass
class ProjectFinding:
    kind: str
    message: str
    path: Path
    line: int
    blocking: bool = True
    subject: tuple[str, ...] = ()
    key: str = ""


def collect(path: Path, module: Module) -> dict[str, Entry]:
    entries: dict[str, Entry] = {}

    def add(name: str, line: int, category: str, signature: tuple, label: str = "") -> None:
        source, line = module.locate(line)
        entries.setdefault(name, Entry(source or path, line, category, signature, label))

    for enum in module.enums:
        stored = tuple(sorted(enum.stored.items()))
        add(enum.name, enum.line, "enum", (tuple(sorted(enum.values)), stored), enum.label)
    for entity in module.entities:
        signature = (tuple(entity.key), tuple(sorted(entity.fields)), tuple(sorted(entity.fixed)))
        add(entity.name, entity.line, "entity", signature, entity.label)
    for term in module.terms:
        add(term.name, term.line, "term", (), term.label)
    for declaration in module.declarations:
        signature = tuple(sorted(declaration.grants)) if declaration.kind == "actor" else ()
        add(declaration.name, declaration.line, declaration.kind, signature, declaration.label)
    for constant in module.constants:
        add(constant.name, constant.line, "const", (constant.low, constant.high), constant.label)
    for derivation in module.derivations:
        signature = (derivation.entity, derivation.source, derivation.mixed, derivation.type, tuple(derivation.sources))
        add(derivation.name, derivation.line, "derive", signature, derivation.label)
    for screen in module.screens:
        add(screen.name, screen.line, "screen", (screen.entity, tuple(screen.shows)), screen.label)
    for machine in module.machines:
        signature = (
            tuple(sorted(machine.states)),
            tuple(sorted(machine.events)),
            machine.initial,
            tuple(sorted(machine.terminals)),
            machine.cyclic,
            tuple(sorted(machine.counters.items())),
        )
        add(machine.name, machine.line, "machine", signature, machine.label)
    for unknown in module.unknowns:
        signature = (
            unknown.policy,
            *(unknown.attributes.get(key, "no" if key in UNKNOWN_FLAGS else "") for key in UNKNOWN_COMPARED),
        )
        add(unknown.identifier, unknown.line, "unknown", signature, unknown.attributes.get("label", ""))
    return entries


def difference(category: str, left: tuple, right: tuple) -> str:
    """Describe a conflict between two definitions of one name, or return an empty string when they agree."""
    parts: list[str] = []
    if category == "enum":
        only_left = sorted(set(left[0]) - set(right[0]))
        only_right = sorted(set(right[0]) - set(left[0]))
        if only_left:
            parts.append(f"only the first has {', '.join(only_left)}")
        if only_right:
            parts.append(f"only the second has {', '.join(only_right)}")
        if left[1] != right[1]:
            parts.append("the stored texts differ")
    elif category == "entity":
        if left[0] and right[0] and left[0] != right[0]:
            parts.append(f"key {', '.join(left[0])} against {', '.join(right[0])}")
        left_fields, right_fields = dict(left[1]), dict(right[1])
        shared = sorted(left_fields.keys() & right_fields.keys())
        for name in shared:
            if left_fields[name] != right_fields[name]:
                parts.append(f"field {name} is {left_fields[name]} against {right_fields[name]}")
        for name in shared:
            if (name in left[2]) != (name in right[2]):
                parts.append(f"field {name} is {'fixed' if name in left[2] else 'not fixed'} against {'fixed' if name in right[2] else 'not fixed'}")
    elif category == "actor":
        if left and right and left != right:
            parts.append(f"permissions {', '.join(left)} against {', '.join(right)}")
    elif category == "const":
        if left != right:
            parts.append(f"range {left[0]}..{left[1]} against {right[0]}..{right[1]}")
    elif category == "machine":
        labels = ("states", "events", "initial state", "terminal states", "cyclic flag", "counters")
        parts = [f"{label} differ" for label, a, b in zip(labels, left, right) if a != b]
    elif category == "unknown":
        parts = [f"{label} {a or 'none'} against {b or 'none'}" for label, a, b in zip(("policy", *UNKNOWN_COMPARED), left, right) if a != b]
    elif left != right:
        parts.append("the definitions differ")
    return "; ".join(parts)


def compare(modules: list[tuple[Path, Module]]) -> list[ProjectFinding]:
    seen: dict[str, Entry] = {}
    findings: list[ProjectFinding] = []
    for path, module in modules:
        for name, entry in collect(path, module).items():
            first = seen.get(name)
            if first is None:
                seen[name] = entry
                continue
            where = f"{first.path.name}:{first.line}"
            if first.category != entry.category and "term" in (first.category, entry.category):
                if first.category == "term":
                    seen[name] = entry
                continue
            if first.category != entry.category:
                findings.append(
                    ProjectFinding(
                        "INCONSISTENT",
                        f"{name} is a {entry.category} here and a {first.category} at {where}",
                        path,
                        entry.line,
                        subject=(name,),
                    )
                )
                continue
            if difference(first.category, first.signature, entry.signature):
                findings.append(
                    ProjectFinding(
                        "INCONSISTENT",
                        f"{first.category} {name} differs from {where}: {difference(first.category, first.signature, entry.signature)}",
                        path,
                        entry.line,
                        subject=(name,),
                    )
                )
                continue
            if entry.category == "unknown" and first.path.resolve() != entry.path.resolve():
                findings.append(
                    ProjectFinding(
                        "REDECLARED",
                        f"unknown {name} is also declared at {where}, so declare it once in a file that both modules import",
                        path,
                        entry.line,
                        blocking=False,
                        subject=(name,),
                    )
                )
            if first.label and entry.label and first.label != entry.label:
                findings.append(
                    ProjectFinding(
                        "LABEL_DIFFERS",
                        f"{name} is labeled '{entry.label}' here and '{first.label}' at {where}",
                        path,
                        entry.line,
                        blocking=False,
                        subject=(name,),
                    )
                )
    occurrences: dict[str, int] = {}
    for finding in findings:
        key = f"{finding.kind}:{'/'.join(finding.subject)}"
        occurrences[key] = occurrences.get(key, 0) + 1
        finding.key = key if occurrences[key] == 1 else f"{key}#{occurrences[key]}"
    return findings
