"""Changes between two versions of a product definition: definitions, findings, reachable states, outcomes, and stored texts that data depends on."""

import io
import subprocess
import tarfile
from dataclasses import dataclass, field
from pathlib import Path

from .checks import Finding, achieved, analyze, check
from .model import Design, Module
from .project import collect, collect_design, difference
from .prose import formula_text
from .syntax import PdlSyntaxError, parse


@dataclass
class DefinitionChange:
    name: str
    category: str
    change: str
    detail: str = ""


@dataclass
class Reach:
    machine: str
    added: list[str]
    removed: list[str]


@dataclass
class OutcomeChange:
    machine: str
    state: str
    event: str
    old: list[str]
    new: list[str]


@dataclass
class Incompatibility:
    """A stored text that existing data can hold and the new version no longer gives the same value."""

    name: str
    value: str
    old: str
    # The stored text of the new version, or empty when the new version drops the value or its stored text.
    new: str


@dataclass
class ModuleDiff:
    module: str
    status: str
    levels: tuple[str, str] = ("", "")
    added_findings: list[dict] = field(default_factory=list)
    resolved_findings: list[dict] = field(default_factory=list)
    definitions: list[DefinitionChange] = field(default_factory=list)
    # None when either version passes the enumeration limit, so reachability was not compared.
    reachable: list[Reach] | None = field(default_factory=list)
    outcomes: list[OutcomeChange] = field(default_factory=list)
    incompatible: list[Incompatibility] = field(default_factory=list)

    @property
    def changed(self) -> bool:
        if self.status != "changed":
            return True
        parts = (self.added_findings, self.resolved_findings, self.definitions, self.reachable, self.outcomes, self.incompatible)
        return any(parts) or self.levels[0] != self.levels[1]


class Unreadable(Exception):
    pass


def read_tree(paths: list[Path]) -> dict[str, tuple[Path, Module | Design]]:
    files: list[Path] = []
    for path in paths:
        files.extend(sorted(path.glob("*.pdl")) if path.is_dir() else [path])
    parsed: dict[str, tuple[Path, Module | Design]] = {}
    for file in files:
        try:
            item = parse(file.read_text(encoding="utf-8"), file)
        except (OSError, UnicodeDecodeError) as error:
            raise Unreadable(f"{file}: cannot read the file: {error}") from error
        except PdlSyntaxError as error:
            raise Unreadable(f"{error.path or file}:{error.line}: HOLE SYNTAX {error.message}") from error
        parsed[item.name] = (file, item)
    return parsed


def checkout(path: Path, revision: str, directory: Path) -> Path:
    """Writes the product definition files of a revision into a directory and returns where the given path lies in it."""
    folder = path if path.is_dir() else path.parent
    top = Path(run_git(folder, "rev-parse", "--show-toplevel").decode().strip())
    archive = run_git(top, "archive", revision, "--", "*.pdl")
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        tar.extractall(directory, filter="data")
    return directory / path.resolve().relative_to(top.resolve())


def run_git(folder: Path, *arguments: str) -> bytes:
    result = subprocess.run(["git", "-C", str(folder), *arguments], capture_output=True)
    if result.returncode != 0:
        raise Unreadable(f"git {' '.join(arguments)} failed: {result.stderr.decode().strip()}")
    return result.stdout


def finding_entry(finding: Finding) -> dict:
    return {"key": finding.key, "kind": finding.kind, "message": finding.message, "blocking": finding.blocking}


def local_entries(path: Path, item: Module | Design) -> dict:
    entries = collect(path, item) if isinstance(item, Module) else collect_design(path, item)
    return {name: entry for name, entry in entries.items() if entry.path == path}


def detail(category: str, old: tuple, new: tuple) -> str:
    if category == "enum":
        return set_change("values", old[0], new[0]) or difference(category, old, new)
    if category == "entity":
        names = set_change("fields", tuple(name for name, _ in old[1]), tuple(name for name, _ in new[1]))
        return "; ".join(part for part in (names, difference(category, old, new)) if part)
    if category == "machine":
        parts = [set_change("states", old[0], new[0]), set_change("events", old[1], new[1])]
        parts += [part for part in difference(category, old, new).split("; ") if part not in ("states differ", "events differ")]
        return "; ".join(part for part in parts if part)
    return difference(category, old, new).replace("the first", "the old version").replace("the second", "the new version")


def set_change(title: str, old: tuple, new: tuple) -> str:
    added, removed = sorted(set(new) - set(old)), sorted(set(old) - set(new))
    parts = [f"{title} added: {', '.join(added)}"] if added else []
    parts += [f"{title} removed: {', '.join(removed)}"] if removed else []
    return "; ".join(parts)


def definitions(old: dict, new: dict) -> list[DefinitionChange]:
    changes = [DefinitionChange(name, new[name].category, "added") for name in sorted(new.keys() - old.keys())]
    changes += [DefinitionChange(name, old[name].category, "removed") for name in sorted(old.keys() - new.keys())]
    for name in sorted(old.keys() & new.keys()):
        before, after = old[name], new[name]
        if before.category != after.category:
            changes.append(DefinitionChange(name, after.category, "changed", f"{before.category} against {after.category}"))
        elif before.signature != after.signature:
            changes.append(DefinitionChange(name, after.category, "changed", detail(after.category, before.signature, after.signature)))
    return changes


def reached(module: Module) -> dict[str, set[str]] | None:
    analysis = analyze(module)
    if analysis.system is None:
        return None if analysis.limited else {}
    system = analysis.system
    # The file that declares an imported machine reports its states, and the checks keep one of the imported states that act alike.
    machines = [
        machine
        for machine in analysis.module.machines
        if not machine.replica and machine.name in system.names and not analysis.module.imported(machine.line)
    ]
    return {
        machine.name.split(".")[-1]: {config[system.names.index(machine.name)] for config in system.seen} for machine in machines
    }


def reachability(old: Module, new: Module) -> list[Reach] | None:
    before, after = reached(old), reached(new)
    if before is None or after is None:
        return None
    result = []
    for machine in sorted(before.keys() | after.keys()):
        added = sorted(after.get(machine, set()) - before.get(machine, set()))
        removed = sorted(before.get(machine, set()) - after.get(machine, set()))
        if added or removed:
            result.append(Reach(machine, added, removed))
    return result


def outcome_table(module: Module) -> dict[tuple[str, str, str], list[str]]:
    """Writes the outcome of each state and event of the machines and events without a machine that the module declares."""
    table: dict[tuple[str, str, str], list[str]] = {}

    def guard(conditions: list) -> str:
        return " & ".join(formula_text(condition) for condition in conditions)

    for machine in module.machines:
        if module.imported(machine.line):
            continue
        for state in machine.states:
            for event in machine.events:
                clauses = [
                    f"{guard(t.conditions) or 'always'} => {t.target}" for t in machine.transitions if t.source == state and t.event == event
                ]
                clauses += [
                    f"{guard(h.conditions) or ('otherwise' if h.state == '*' else 'always')} => {h.kind}"
                    for h in machine.handlings
                    if h.event == event and h.state in (state, "*")
                ]
                table[(machine.name, state, event)] = sorted(clauses)
    for request in module.requests:
        if module.imported(request.line):
            continue
        clauses = [f"{guard(t.conditions) or 'always'} => {', '.join(f'{p} = {v}' for p, v in t.updates) or 'accept'}" for t in request.transitions]
        clauses += [f"{guard(h.conditions) or 'otherwise'} => {h.kind}" for h in request.handlings]
        table[("", "", request.name)] = sorted(clauses)
    return table


def outcomes(old: Module, new: Module) -> list[OutcomeChange]:
    before, after = outcome_table(old), outcome_table(new)
    return [
        OutcomeChange(*key, before[key], after[key])
        for key in sorted(before.keys() & after.keys())
        if before[key] != after[key]
    ]


def stored_texts(module: Module) -> dict[str, dict[str, str]]:
    texts = {enum.name: dict(enum.stored) for enum in module.enums if not module.imported(enum.line)}
    texts.update({m.name: dict(m.state_stored) for m in module.machines if not module.imported(m.line)})
    return texts


def incompatibilities(old: Module, new: Module) -> list[Incompatibility]:
    before, after = stored_texts(old), stored_texts(new)
    result = []
    for name in sorted(before):
        for value, text in sorted(before[name].items()):
            current = after.get(name, {}).get(value, "")
            if current != text:
                result.append(Incompatibility(name, value, text, current))
    return result


def compare_modules(old: Module, new: Module, old_path: Path, new_path: Path) -> ModuleDiff:
    old_findings, new_findings = check(old), check(new)
    old_keys = {finding.key: finding for finding in old_findings}
    new_keys = {finding.key: finding for finding in new_findings}
    return ModuleDiff(
        new.name,
        "changed",
        (achieved([f.level for f in old_findings]), achieved([f.level for f in new_findings])),
        [finding_entry(new_keys[key]) for key in new_keys if key not in old_keys],
        [finding_entry(old_keys[key]) for key in old_keys if key not in new_keys],
        definitions(local_entries(old_path, old), local_entries(new_path, new)),
        reachability(old, new),
        outcomes(old, new),
        incompatibilities(old, new),
    )


def fingerprint(path: Path, item: Module | Design) -> list[str]:
    """Returns the texts of a file and of every file that it imports, which decide everything the compiler reads of it."""
    sources = item.sources if isinstance(item, Module) else []
    return [path.read_text(encoding="utf-8"), *(source.read_text(encoding="utf-8") for _, source in sources)]


def compare_trees(old_paths: list[Path], new_paths: list[Path]) -> list[ModuleDiff]:
    old, new = read_tree(old_paths), read_tree(new_paths)
    result = []
    for name in sorted(old.keys() | new.keys()):
        if name not in old:
            result.append(ModuleDiff(name, "added"))
            continue
        (old_path, before) = old[name]
        if name not in new:
            gone = ModuleDiff(name, "removed")
            if isinstance(before, Module):
                gone.incompatible = [Incompatibility(n, v, t, "") for n, texts in sorted(stored_texts(before).items()) for v, t in sorted(texts.items())]
            result.append(gone)
            continue
        (new_path, after) = new[name]
        if fingerprint(old_path, before) == fingerprint(new_path, after):
            continue
        if isinstance(before, Module) and isinstance(after, Module):
            result.append(compare_modules(before, after, old_path, new_path))
        else:
            result.append(ModuleDiff(name, "changed", definitions=definitions(local_entries(old_path, before), local_entries(new_path, after))))
    return [item for item in result if item.changed]
