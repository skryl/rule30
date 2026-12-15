"""Cross-check forward strip states and diagonals against the reverse search."""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from prize_boundary import advance, from_response
from prize_gaps import accepts_response, response_prefixes

ROOT = Path(__file__).resolve().parents[1]
COMPILER = shutil.which("g++") or shutil.which("clang++")


def replay(word, width, extra):
    """Direct integer updates and the Python backward strip test."""
    u = from_response(word)
    seen = ""
    for k in range(len(word) + extra):
        seen += "0" if u & 1 else "1"
        u = advance(u)
        if not u & 1 or not accepts_response(seen, width):
            return k
        u = advance(u)
    return len(word) + extra


@unittest.skipUnless(COMPILER, "requires g++ or clang++")
class PrizeChannelSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.program = Path(directory.name) / "prize_channel_search"
        subprocess.run([COMPILER, "-std=c++17", "-O3", str(ROOT / "prize_channel_search.cpp"),
                        "-o", str(cls.program)], check=True)

    def search(self, width, pairs, extra):
        output = subprocess.check_output([self.program, "--width", str(width),
                                          "--pairs", str(pairs), "--extra", str(extra)], text=True)
        return dict(field.split("=") for field in output.split())

    def test_reverse(self):
        for width, pairs, extra in ((1, 4, 4), (3, 4, 1), (7, 6, 2), (8, 8, 5), (11, 12, 7)):
            result = self.search(width, pairs, extra)
            lengths = {word: replay(word, width, extra)
                       for word in response_prefixes(pairs, width)}
            self.assertEqual(len(lengths), int(result["prefixes"]))
            self.assertEqual(lengths[result["response_prefix"]], max(lengths.values()))
            survivors = sum(value == pairs + extra for value in lengths.values())
            if survivors:
                self.assertEqual(result["status"], "unresolved")
                self.assertEqual(int(result["survivors"]), survivors)
                self.assertNotIn("max_pairs", result)
            else:
                self.assertEqual(result["status"], "complete")
                self.assertEqual(int(result["max_pairs"]), max(lengths.values()))

    def test_wide(self):
        result = self.search(11, 48, 32)
        self.assertEqual(result["status"], "complete")
        self.assertEqual(int(result["states"]), 241)
        self.assertEqual(int(result["prefixes"]), 247818)
        self.assertEqual(int(result["max_pairs"]), 57)
        self.assertEqual(replay(result["response_prefix"], 11, 32), 57)

    def test_limits(self):
        for w, p, e in ((0, 1, 1), (23, 1, 1), (8, 0, 1), (8, 129, 1),
                        (8, 128, 65), (8, 10, 0), (8, "1a", 1)):
            proc = subprocess.run([self.program, "--width", str(w), "--pairs", str(p),
                                   "--extra", str(e)], capture_output=True)
            self.assertEqual(proc.returncode, 2)
