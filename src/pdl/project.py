"""Cross-module consistency check for the modules of one product definition."""

from dataclasses import dataclass, field, replace
from pathlib import Path

from .model import Design, EntityDefinition, Module, Unknown
from .syntax import UNKNOWN_FLAGS, PdlSyntaxError, parse

UNKNOWN_COMPARED = ("provisional", "verified", "open")


@dataclass
class Definition:
    """The modules and design files of one product definition, with the files that cannot be read."""

    modules: list[tuple[Path, Module]] = field(default_factory=list)
    designs: list[tuple[Path, Design]] = field(default_factory=list)
    errors: list[PdlSyntaxError] = field(default_factory=list)
    unreadable: list[tuple[Path, Exception]] = field(default_factory=list)


def load(files: list[Path]) -> Definition:
    definition = Definition()
    for path in files:
        try:
            parsed = parse(path.read_text(encoding="utf-8"), path)
        except PdlSyntaxError as error:
            error.path = error.path or path
            definition.errors.append(error)
        except (OSError, UnicodeDecodeError) as error:
            definition.unreadable.append((path, error))
        else:
            if isinstance(parsed, Design):
                definition.designs.append((path, parsed))
            else:
                definition.modules.append((path, parsed))
    return definition


def beside(source: Path) -> Definition:
    """Load the other files of the product definition that the given file belongs to."""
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
        merged.requests += module.requests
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


def statement_assumptions(module: Module) -> list[tuple[str, tuple[str, ...], int, list[str]]]:
    owners: list[tuple[str, tuple[str, ...], int, list[str]]] = []
    for kind, items in (
        ("constant", module.constants),
        ("screen", module.screens),
        ("derivation", module.derivations),
        ("invariant", module.invariants),
        ("premise", module.premises),
        ("property", module.assertions),
    ):
        owners += [
            (f"{kind} {item.name}", (item.name,), item.line, item.assumes) for item in items if not module.imported(item.line)
        ]
    owners += [(f"law {law.identifier}", (law.identifier,), law.line, law.assumes) for law in module.laws]
    owners += [(f"fair {machine}.{event}", (machine, event), line, assumes) for line, machine, event, assumes in module.fair]
    return owners


def referenced_unknowns(module: Module) -> set[str]:
    referenced: set[str] = set()
    for rule in module.rules:
        referenced.update(rule.assumes)
    for *_, assumes in statement_assumptions(module):
        referenced.update(assumes)
    for machine in module.machines:
        if module.imported(machine.line):
            continue
        for item in (*machine.transitions, *machine.handlings):
            referenced.update(item.assumes)
    for request in module.requests:
        if module.imported(request.line):
            continue
        for item in (*request.transitions, *request.handlings):
            referenced.update(item.assumes)
    for reaction in module.reactions:
        if not module.imported(reaction.line):
            referenced.update(name for clause in reaction.clauses for name in clause.assumes)
    return referenced


def unverified(unknown: Unknown) -> bool:
    return "provisional" in unknown.attributes and unknown.attributes.get("verified") != "yes"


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
            tuple(sorted(machine.state_stored.items())),
            tuple(
                sorted(
                    (event, tuple((parameter.name, parameter.type) for parameter in parameters))
                    for event, parameters in machine.parameters.items()
                )
            ),
        )
        add(machine.name, machine.line, "machine", signature, machine.label)
    for request in module.requests:
        add(request.name, request.line, "event", (), request.label)
    for binding in module.bindings:
        # A define shares its target with the enum or the field that it binds, so its entry takes a name of its own.
        add(f"define {binding.target}", binding.line, "define", ())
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
        labels = ("states", "events", "initial state", "terminal states", "cyclic flag", "counters", "the stored texts", "event parameters")
        parts = [f"{label} differ" for label, a, b in zip(labels, left, right) if a != b]
    elif category == "unknown":
        parts = [f"{label} {a or 'none'} against {b or 'none'}" for label, a, b in zip(("policy", *UNKNOWN_COMPARED), left, right) if a != b]
    elif category == "design screen":
        parts.append("a product definition defines a screen once")
    elif category == "event":
        parts.append("a product definition defines an event once")
    elif category == "define":
        parts.append("a product definition defines a variable once")
    elif left != right:
        parts.append("the definitions differ")
    return "; ".join(parts)


def collect_design(path: Path, design: Design) -> dict[str, Entry]:
    entries: dict[str, Entry] = {}
    for screen in design.screens:
        entries.setdefault(screen.name, Entry(path, screen.line, "design screen", (), screen.label))
    return entries


def unused(modules: list[tuple[Path, Module]], designs: list[tuple[Path, Design]]) -> list[ProjectFinding]:
    """Report each permission and each settled unknown value that no statement of any file of the product definition uses."""
    screens = [screen for _, design in designs for screen in design.screens]
    required = {link.path for screen in screens for link in screen.links if link.kind == "opens"}
    assumed = {name for screen in screens for name in screen.assumes}
    for _, module in modules:
        required.update(actor for screen in module.screens for actor in screen.actors)
        own = [request for request in module.requests if not module.imported(request.line)]
        for owner in (*module.machines, *own):
            required.update(actor for item in (*owner.transitions, *owner.handlings) for actor in item.actors)
        assumed |= referenced_unknowns(module)
    findings: list[ProjectFinding] = []
    reported: set[str] = set()

    def note(path: Path, module: Module, name: str, line: int, message: str) -> None:
        if module.locate(line)[0] is None and name not in reported:
            reported.add(name)
            findings.append(ProjectFinding("UNREFERENCED", message, path, line, blocking=False, subject=(name,)))

    for path, module in modules:
        for declaration in module.declarations:
            if declaration.kind == "permission" and declaration.name not in required:
                message = f"permission {declaration.name} is not required by any event, clause, or screen of the product definition"
                note(path, module, declaration.name, declaration.line, message)
        for unknown in module.unknowns:
            # An unverified decision already has its own note, so the consistency check reports it as unused only once it is verified.
            if unknown.policy == "value" and unknown.identifier not in assumed and not unverified(unknown):
                message = f"unknown {unknown.identifier} is not assumed by any statement, clause, or screen of the product definition"
                note(path, module, unknown.identifier, unknown.line, message)
    return findings


def untriggered(modules: list[tuple[Path, Module]], designs: list[tuple[Path, Design]]) -> list[ProjectFinding]:
    """Report each event that a permission causes and no screen triggers, once the product definition has a design file."""
    triggered = {link.path for _, design in designs for screen in design.screens for link in screen.links if link.kind == "triggers"}
    permissions = {d.name for _, module in modules for d in module.declarations if d.kind == "permission"}
    findings: list[ProjectFinding] = []
    for path, module in modules if designs else []:
        owners = [(machine.name, machine) for machine in module.machines if not module.imported(machine.line)]
        owners += [("", request) for request in module.requests if not module.imported(request.line)]
        for machine, owner in owners:
            for item in (*owner.transitions, *owner.handlings):
                name = f"{machine}.{item.event}" if machine else item.event
                if name in triggered or not permissions.intersection(item.actors):
                    continue
                triggered.add(name)
                source, line = module.locate(item.line)
                message = f"no screen triggers {name}, which a permission causes"
                subject = (machine, item.event) if machine else (item.event,)
                findings.append(ProjectFinding("UNTRIGGERED", message, source or path, line, blocking=False, subject=subject))
    return findings


def compare(modules: list[tuple[Path, Module]], designs: list[tuple[Path, Design]] | None = None) -> list[ProjectFinding]:
    seen: dict[str, Entry] = {}
    findings: list[ProjectFinding] = []
    designs = designs or []
    collected = [(path, collect(path, module)) for path, module in modules]
    collected += [(path, collect_design(path, design)) for path, design in designs]
    for path, entries in collected:
        for name, entry in entries.items():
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
            # A module that imports an event without a machine or a define sees the definition of the file that declares it.
            shared = entry.category in ("event", "define") and first.path.resolve() == entry.path.resolve()
            if not shared and difference(first.category, first.signature, entry.signature):
                named = name if entry.category == "define" else f"{first.category} {name}"
                findings.append(
                    ProjectFinding(
                        "INCONSISTENT",
                        f"{named} differs from {where}: {difference(first.category, first.signature, entry.signature)}",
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
    findings += unused(modules, designs) + untriggered(modules, designs)
    occurrences: dict[str, int] = {}
    for finding in findings:
        key = f"{finding.kind}:{'/'.join(finding.subject)}"
        occurrences[key] = occurrences.get(key, 0) + 1
        finding.key = key if occurrences[key] == 1 else f"{key}#{occurrences[key]}"
    return findings
