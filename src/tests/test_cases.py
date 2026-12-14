"""Comparison of each case folder's product definition files with the documents and findings stored beside them."""

import os
import unittest
from pathlib import Path

from pdl.checks import check, check_design
from pdl.model import Design
from pdl.project import beside
from pdl.render import render, render_design
from pdl.syntax import parse

CASES = Path(__file__).parent / "cases"
UPDATE = os.environ.get("PDL_UPDATE_CASES") == "1"


def outputs(sources: list[Path]) -> dict[str, str]:
    """Build every file of a case, naming the file on each finding line only when the case holds several."""
    documents: dict[str, str] = {}
    listing = ""
    for source in sources:
        parsed = parse(source.read_text(encoding="utf-8"), source)
        findings = check_design(parsed, beside(source)) if isinstance(parsed, Design) else check(parsed)
        failed = any(finding.blocking for finding in findings)
        prefix = f"{source.name}:" if len(sources) > 1 else ""
        listing += "".join(
            f"{prefix}{finding.line}: {'HOLE' if finding.blocking else 'NOTE'} {finding.kind} {finding.message}\n"
            for finding in findings
        )
        if isinstance(parsed, Design):
            document = render_design(parsed, beside(source), findings, "ko", draft=failed)
        else:
            document = render(parsed, findings, "ko", draft=failed)
        documents[f"{parsed.name}{'.draft' if failed else ''}.md"] = document
    return {**documents, "findings.txt": listing}


class CaseTest(unittest.TestCase):
    def test_every_case_matches_its_stored_outputs(self):
        folders = sorted(path for path in CASES.iterdir() if path.is_dir())
        self.assertTrue(folders)
        for folder in folders:
            with self.subTest(case=folder.name):
                sources = sorted(folder.glob("*.pdl"))
                self.assertTrue(sources, "a case holds at least one product definition file")
                expected = outputs(sources)
                if UPDATE:
                    for stale in folder.iterdir():
                        if stale not in sources and stale.name not in expected:
                            stale.unlink()
                    for name, text in expected.items():
                        (folder / name).write_text(text, encoding="utf-8")
                stored = {path.name: path.read_text(encoding="utf-8") for path in folder.iterdir() if path not in sources}
                self.assertEqual(stored, expected)
