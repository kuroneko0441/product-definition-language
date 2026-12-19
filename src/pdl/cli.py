"""Command line entry point that builds modules one at a time."""

import argparse
import json
import sys
import tempfile
from collections.abc import Callable
from dataclasses import asdict
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path

from .checks import DEFAULT_LEVEL, LEVELS, Finding, achieved, compile_text
from .diff import ModuleDiff, Unreadable, checkout, compare_trees
from .model import Design, Module
from .narrate import narrate, narrate_outcome, narrate_refusal
from .scenarios import Scenario, ScenarioSet, generate
from .scenarios import differences as scenario_differences, record as scenario_snapshot
from .stored import differences, snapshot
from .syntax import PdlSyntaxError, parse
from .project import beside, compare, load
from .prose import Names
from .reference import reference
from .render import render, render_design


def read_module(path: Path, require: str = DEFAULT_LEVEL) -> tuple[Module | Design | None, list[Finding]] | None:
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        print(f"{path}: cannot read the file: {error}", file=sys.stderr)
        return None
    return compile_text(text, path, require)


def finding_record(path: Path, finding: Finding, narrative: str = "") -> dict:
    return {
        "path": str(finding.path or path),
        "line": finding.line,
        "kind": finding.kind,
        "key": finding.key,
        "blocking": finding.blocking,
        "level": finding.level or None,
        "message": finding.message,
        "subject": list(finding.subject),
        "witness": asdict(finding.witness) if finding.witness else None,
        "narrative": narrative or None,
    }


def process(path: Path, options: argparse.Namespace, records: list[dict]) -> bool:
    compiled = read_module(path, options.require)
    if compiled is None:
        return False
    module, findings = compiled
    human = options.format == "text"
    names = Names(module, options.language) if isinstance(module, Module) else None
    for finding in findings:
        narrative = narrate(finding.witness, names, options.language) if names and finding.witness else ""
        records.append(finding_record(path, finding, narrative))
        if human:
            label = "HOLE" if finding.blocking else "NOTE"
            print(f"{finding.path or path}:{finding.line}: {label} {finding.kind} {finding.message}")
            if narrative:
                print(f"    {narrative}")
    failed = any(finding.blocking for finding in findings)
    if human and isinstance(module, Design):
        print(f"{module.name}: design {'has holes' if failed else 'checked'}")
    elif human and module is not None:
        print(f"{module.name}: reaches {achieved([finding.level for finding in findings]) or 'no level'}")
    if module is None or options.command == "check":
        return not failed
    if failed and not options.draft:
        if human:
            print(f"{module.name}: build failed")
        return False
    output = options.output or Path("build")
    output.mkdir(parents=True, exist_ok=True)
    suffix = ".draft.md" if failed else ".md"
    target = output / f"{module.name}{suffix}"
    if isinstance(module, Design):
        document = render_design(module, beside(path), findings, options.language, draft=failed)
    else:
        document = render(module, findings, options.language, draft=failed)
    target.write_text(document, encoding="utf-8")
    if human:
        print(f"{module.name}: {'draft written to' if failed else 'built'} {target}")
    return not failed


def build_file(path: Path, output_directory: Path, language: str, draft: bool = False) -> bool:
    options = argparse.Namespace(
        command="build", output=output_directory, language=language, draft=draft, format="text", require=DEFAULT_LEVEL
    )
    return process(path, options, [])


def expand(paths: list[Path]) -> list[Path]:
    files: list[Path] = []
    for path in paths:
        files.extend(sorted(path.glob("*.pdl")) if path.is_dir() else [path])
    return files


def check_consistency(paths: list[Path]) -> bool:
    definition = load(expand(paths))
    for error in definition.errors:
        print(f"{error.path}:{error.line}: HOLE SYNTAX {error.message}")
    for path, error in definition.unreadable:
        print(f"{path}: cannot read the file: {error}", file=sys.stderr)
    clean = not definition.errors and not definition.unreadable
    findings = compare(definition.modules, definition.designs)
    for finding in findings:
        label = "HOLE" if finding.blocking else "NOTE"
        print(f"{finding.path}:{finding.line}: {label} {finding.kind} {finding.message}")
    counted = f"{len(definition.modules)} modules" + (f" and {len(definition.designs)} design files" if definition.designs else "")
    print(f"{counted} compared, {sum(1 for f in findings if f.blocking)} inconsistencies")
    return clean and not any(finding.blocking for finding in findings)


def scenario_record(scenario: Scenario, names: Names, language: str) -> dict:
    if scenario.end is None:
        narrative = narrate_refusal(scenario.steps, names, language)
    else:
        changes = {name: value for name, value in scenario.end.items() if scenario.start.get(name) != value}
        narrative = narrate_outcome(scenario.steps, changes, names, language)
    return {**asdict(scenario), "run": scenario.run or None, "narrative": narrative}


def generate_scenarios(paths: list[Path]) -> tuple[list[tuple[Path, Module, ScenarioSet]], bool]:
    generated = []
    clean = True
    for path in expand(paths):
        try:
            module = parse(path.read_text(encoding="utf-8"), path)
        except (OSError, UnicodeDecodeError) as error:
            print(f"{path}: cannot read the file: {error}", file=sys.stderr)
            clean = False
            continue
        except PdlSyntaxError as error:
            print(f"{error.path or path}:{error.line}: HOLE SYNTAX {error.message}")
            clean = False
            continue
        if isinstance(module, Module):
            generated.append((path, module, generate(module)))
    return generated, clean


def read_snapshot(path: Path) -> dict | None:
    try:
        expected = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
        print(f"{path}: cannot read the snapshot: {error}", file=sys.stderr)
        return None
    if not isinstance(expected, dict):
        print(f"{path}: cannot read the snapshot: it is not a JSON object", file=sys.stderr)
        return None
    return expected


def write_or_check(text: str, actual: dict, options: argparse.Namespace, differences: Callable[[dict, dict], list[str]]) -> bool:
    """Compares the snapshot of --check with the product definition, or writes the snapshot to --output or prints it."""
    if options.check:
        expected = read_snapshot(options.check)
        if expected is None:
            return False
        found = differences(expected, actual)
        for line in found:
            print(line)
        print(f"{options.check}: {'differs from the product definition' if found else 'matches the product definition'}")
        return not found
    if options.output:
        options.output.write_text(text, encoding="utf-8")
        print(f"{options.output}: written")
    else:
        print(text, end="")
    return True


def export_scenarios(generated: list[tuple[Path, Module, ScenarioSet]], options: argparse.Namespace) -> bool:
    owners: dict[str, Path] = {}
    clean = True
    for path, module, _ in generated:
        if module.name in owners:
            print(f"{path}: INCONSISTENT the module {module.name} is also declared in {owners[module.name]}")
            clean = False
        owners.setdefault(module.name, path)
    if not clean:
        return False
    actual = scenario_snapshot([scenarios for _, _, scenarios in generated])
    return write_or_check(json.dumps(actual, ensure_ascii=False, indent=2) + "\n", actual, options, scenario_differences)


def list_scenarios(paths: list[Path], options: argparse.Namespace) -> bool:
    generated_sets, clean = generate_scenarios(paths)
    if options.output or options.check:
        return clean and export_scenarios(generated_sets, options)
    records = []
    for path, module, generated in generated_sets:
        names = Names(module, options.language)
        scenarios = [scenario_record(scenario, names, options.language) for scenario in generated.scenarios]
        records.append({"path": str(path), "module": module.name, "enumerated": generated.enumerated, "scenarios": scenarios})
        if options.format == "json":
            continue
        if not generated.enumerated:
            print(f"{module.name}: the states pass the enumeration limit, so no scenario was generated")
            continue
        print(f"{module.name}: {len(scenarios)} scenarios")
        for number, scenario in enumerate(scenarios, start=1):
            print(f"  {number}. {scenario['narrative']}")
            if scenario["run"]:
                print(f"     {scenario['run']}")
    if options.format == "json":
        print(json.dumps(records, ensure_ascii=False, indent=2))
    return clean


def print_diff(item: ModuleDiff) -> None:
    if item.status != "changed":
        print(f"{item.module}: {item.status}")
        for gone in item.incompatible:
            print(f"  INCOMPATIBLE {gone.name}.{gone.value} stored as {gone.old} is removed")
        return
    old, new = (level or "no level" for level in item.levels)
    if item.levels == ("", "") and not item.added_findings and not item.resolved_findings:
        print(f"{item.module}: changed")
    else:
        print(f"{item.module}: reaches {new}" if old == new else f"{item.module}: reaches {old} -> {new}")
    for finding in item.added_findings:
        print(f"  + {finding['kind']} {finding['message']}")
    for finding in item.resolved_findings:
        print(f"  - {finding['kind']} {finding['message']}")
    for change in item.definitions:
        print(f"  {change.change} {change.category} {change.name}" + (f": {change.detail}" if change.detail else ""))
    if item.reachable is None:
        print("  reachable states not compared, because the states pass the enumeration limit")
    for reach in item.reachable or []:
        parts = [f"now reaches {', '.join(reach.added)}"] if reach.added else []
        parts += [f"no longer reaches {', '.join(reach.removed)}"] if reach.removed else []
        print(f"  {reach.machine}: {'; '.join(parts)}")
    for outcome in item.outcomes:
        where = f"{outcome.machine} = {outcome.state} on {outcome.event}" if outcome.machine else outcome.event
        print(f"  {where}: {' | '.join(outcome.old) or 'nothing'} -> {' | '.join(outcome.new) or 'nothing'}")
    for change in item.incompatible:
        result = f"is stored as {change.new}" if change.new else "is removed"
        print(f"  INCOMPATIBLE {change.name}.{change.value} stored as {change.old} {result}")


def compare_versions(options: argparse.Namespace) -> bool:
    paths: list[Path] = options.paths
    try:
        with tempfile.TemporaryDirectory() as directory:
            if options.base:
                old_paths = [checkout(path, options.base, Path(directory)) for path in paths]
                new_paths = paths
            elif len(paths) == 2:
                old_paths, new_paths = [paths[0]], [paths[1]]
            else:
                print("diff needs an old and a new path, or paths with --base", file=sys.stderr)
                return False
            changes = compare_trees(old_paths, new_paths)
    except Unreadable as error:
        print(error, file=sys.stderr)
        return False
    if options.format == "json":
        print(json.dumps([{**asdict(item), "levels": list(item.levels)} for item in changes], ensure_ascii=False, indent=2))
    else:
        for item in changes:
            print_diff(item)
        print(f"{len(changes)} modules changed, {sum(len(item.incompatible) for item in changes)} stored texts incompatible")
    return True


def export_stored(options: argparse.Namespace) -> bool:
    definition = load(expand(options.paths))
    for error in definition.errors:
        print(f"{error.path}:{error.line}: HOLE SYNTAX {error.message}")
    for path, error in definition.unreadable:
        print(f"{path}: cannot read the file: {error}", file=sys.stderr)
    result = snapshot(definition.modules)
    for conflict in result.conflicts:
        print(conflict)
    if definition.errors or definition.unreadable or result.conflicts:
        return False
    return write_or_check(json.dumps(result.record(), ensure_ascii=False, indent=2) + "\n", result.record(), options, differences)


def release() -> str:
    try:
        return version("product-definition-language")
    except PackageNotFoundError:
        return "unknown, run from a source tree"


def main(arguments: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="pdl")
    parser.add_argument("command", choices=["build", "check", "consistency", "scenarios", "diff", "stored", "reference"])
    parser.add_argument("paths", nargs="*", type=Path)
    parser.add_argument(
        "--output", type=Path, help="the directory that build writes to, build unless given, or the file that stored or scenarios writes"
    )
    parser.add_argument("--language", choices=["ko", "en"], default="ko")
    parser.add_argument("--draft", action="store_true")
    parser.add_argument("--format", choices=["text", "json"], default="text")
    parser.add_argument("--require", choices=LEVELS, default=DEFAULT_LEVEL)
    parser.add_argument("--base", help="the git revision that diff compares the paths with")
    parser.add_argument("--check", type=Path, help="the snapshot that stored or scenarios compares the product definition with")
    parser.add_argument("--version", action="version", version=f"pdl {release()}")
    options = parser.parse_args(arguments)
    if options.command == "reference":
        print(reference(), end="")
        return 0
    if not options.paths:
        parser.error(f"{options.command} needs at least one path")
    if options.command == "consistency":
        return 0 if check_consistency(options.paths) else 1
    if options.command == "scenarios":
        return 0 if list_scenarios(options.paths, options) else 1
    if options.command == "diff":
        return 0 if compare_versions(options) else 1
    if options.command == "stored":
        return 0 if export_stored(options) else 1
    records: list[dict] = []
    results = [process(path, options, records) for path in expand(options.paths)]
    if options.format == "json":
        print(json.dumps(records, ensure_ascii=False, indent=2))
    return 0 if all(results) else 1
