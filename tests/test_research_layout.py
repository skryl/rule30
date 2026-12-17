"""Regression checks for the research directory and the short command line."""

import re
import subprocess
import sys
import unittest
from urllib.parse import unquote, urlsplit

from research import REPO_ROOT
from research.catalog import ROOT, indexes, studies


class ResearchLayout(unittest.TestCase):
    def test_relative_links(self):
        """Check links in active guides and study notes after files move."""
        topics = ["Rule30", "native", "paper", "results", "scripts", "tests"]
        notes = [REPO_ROOT / "README.md", *(REPO_ROOT / topic / "README.md" for topic in topics)]
        notes.extend((REPO_ROOT / "guide").glob("*.md"))
        notes.extend(ROOT.rglob("README.md"))
        missing = []
        for note in notes:
            for target in re.findall(r"\]\(([^)\s]+)\)", note.read_text(encoding="utf8")):
                url = urlsplit(target)
                # The notes also use indexed function notation such as f[n](i[n]).
                if url.scheme or url.netloc or not url.path or "[" in url.path:
                    continue
                if not (note.parent / unquote(url.path)).exists():
                    missing.append(f"{note.relative_to(REPO_ROOT)} links to {target}")
        self.assertEqual(missing, [])

    def test_study_scripts(self):
        files = list(ROOT.glob("*/*/*.py"))
        self.assertTrue(files)
        self.assertCountEqual(
            files,
            [s.path.parent / name for s in studies() for name in s.scripts if name.endswith(".py")],
        )
        self.assertEqual(len(files), len({f.stem for f in files}), "Ambiguous script name")
        for file in files:
            self.assertTrue(file.stem.isidentifier(), file)

    def test_topic_indexes(self):
        for path, expected in indexes():
            self.assertTrue(path.read_text(encoding="utf8") == expected,
                            f"Run python3 -m research.catalog to update {path.relative_to(REPO_ROOT)}")

    def run_script(self, *args):
        return subprocess.run([sys.executable, "-m", "research", *args], cwd=REPO_ROOT,
                              text=True, capture_output=True, timeout=30)

    def test_short_command(self):
        short = self.run_script("rule30", "000")
        self.assertEqual(short.returncode, 0, short.stderr)
        self.assertEqual(short.stdout.splitlines()[-1].split(), ["12", "HALT", "empty"])
        limited = self.run_script("rule30.py", "000", "--steps", "2")
        self.assertEqual(limited.returncode, 0, limited.stderr)
        self.assertNotIn("HALT", limited.stdout)
        self.assertEqual(limited.stdout.splitlines()[-1].split(), ["8", "0", "0"])

    def test_invalid_name(self):
        result = self.run_script("../rule30.py")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Expected a script name", result.stderr)
