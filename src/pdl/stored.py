"""The stored texts of a product definition as one snapshot, which an app compares with the values that its code and database hold."""

from dataclasses import dataclass, field
from pathlib import Path

from .model import Module


@dataclass
class Snapshot:
    # Each enum or machine name maps each value or state that has a stored text to that text.
    enums: dict[str, dict[str, str]] = field(default_factory=dict)
    machines: dict[str, dict[str, str]] = field(default_factory=dict)
    conflicts: list[str] = field(default_factory=list)

    def record(self) -> dict[str, dict[str, dict[str, str]]]:
        return {
            "enums": {name: dict(sorted(texts.items())) for name, texts in sorted(self.enums.items())},
            "machines": {name: dict(sorted(texts.items())) for name, texts in sorted(self.machines.items())},
        }


def add(group: dict[str, dict[str, str]], name: str, texts: dict[str, str], where: str, owners: dict, conflicts: list[str]) -> None:
    if not texts:
        return
    if name in group and group[name] != texts:
        conflicts.append(f"{where}: INCONSISTENT the stored texts of {name} differ from {owners[name]}")
        return
    group.setdefault(name, dict(texts))
    owners.setdefault(name, where)


def snapshot(modules: list[tuple[Path, Module]]) -> Snapshot:
    result = Snapshot()
    owners: dict[str, str] = {}
    for path, module in modules:
        for enum in module.enums:
            source, line = module.locate(enum.line)
            add(result.enums, enum.name, enum.stored, f"{source or path}:{line}", owners, result.conflicts)
        for machine in module.machines:
            source, line = module.locate(machine.line)
            add(result.machines, machine.name, machine.state_stored, f"{source or path}:{line}", owners, result.conflicts)
    return result


def differences(expected: dict, actual: dict) -> list[str]:
    """Names each value whose stored text the snapshot and the product definition disagree on."""
    lines = []
    for group in ("enums", "machines"):
        old, new = expected.get(group, {}), actual.get(group, {})
        for name in sorted(old.keys() | new.keys()):
            before, after = old.get(name, {}), new.get(name, {})
            for value in sorted(before.keys() | after.keys()):
                if before.get(value) != after.get(value):
                    lines.append(f"{name}.{value}: snapshot {before.get(value, 'none')}, definition {after.get(value, 'none')}")
    return lines
