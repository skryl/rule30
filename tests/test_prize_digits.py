"""Compare the diagonal search with arbitrary-precision direct iteration."""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from prize_boundary import advance

ROOT = Path(__file__).resolve().parents[1]
COMPILER = shutil.which("g++") or shutil.which("clang++")
ALLOWED = {1, 2, 4, 5, 8}


def escape(u, through):
    for k in range(through + 1):
        if u % 16 not in ALLOWED:
            return k
        u = advance(advance(u))
    return None


@unittest.skipUnless(COMPILER, "requires g++ or clang++")
class PrizeDigits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.program = Path(directory.name) / "prize_digits"
        subprocess.run([COMPILER, "-std=c++17", "-O2", str(ROOT / "prize_digits.cpp"),
                        "-o", str(cls.program)], check=True)

    def search(self, bits, through):
        output = subprocess.check_output(
            [self.program, "--bits", str(bits), "--through", str(through)], text=True)
        return dict(field.split("=") for field in output.split())

    def test_direct(self):
        for bits, through in ((12, 5), (12, 6), (18, 13), (18, 14), (24, 11), (24, 40)):
            tested = {u: escape(u, through) for u in range(596, 1 << bits, 4096)}
            result = self.search(bits, through)
            self.assertEqual(int(result["inputs"]), len(tested))
            prefixes = sum(k is None or k >= bits // 2 - 1 for k in tested.values())
            self.assertEqual(int(result["prefix_survivors"]), prefixes)
            survivors = [u for u, k in tested.items() if k is None]
            if survivors:
                self.assertEqual(result["status"], "unresolved")
                self.assertEqual(int(result["survivors"]), len(survivors))
                self.assertEqual(int(result["first_survivor"]), min(survivors))
                self.assertNotIn("max_escape", result)
            else:
                self.assertEqual(result["status"], "complete")
                best = max(tested.values())
                first = min(u for u, k in tested.items() if k == best)
                self.assertEqual(int(result["max_escape"]), best)
                self.assertEqual(int(result["witness"]), first)

    def test_record(self):
        result = self.search(40, 106)
        self.assertEqual(result, {
            "bits": "40", "through": "106", "inputs": "268435456",
            "prefix_survivors": "987", "status": "complete",
            "max_escape": "25", "witness": "734710542932",
        })
        self.assertEqual(escape(int(result["witness"]), 106), 25)

    def test_wide(self):
        # Exercise the high half of the diagonal word.
        result = self.search(68, 92)
        self.assertEqual(result["status"], "complete")
        witness = int(result["witness"])
        self.assertEqual(witness % 4096, 596)
        self.assertEqual(escape(witness, 92), int(result["max_escape"]))

    def test_large_witnesses(self):
        for width, u, expected in ((80, 363582354938375154397780, 55),
                                   (96, 77504307701084215442954269268, 68)):
            self.assertLess(u, 1 << width)
            self.assertEqual(u % 4096, 596)
            self.assertEqual(escape(u, expected), expected)

    def test_limits(self):
        for bits, through in ((10, 40), (21, 40), (128, 64), (20, 8), (40, 107), (20, "9x")):
            proc = subprocess.run([self.program, "--bits", str(bits), "--through", str(through)],
                                  capture_output=True)
            self.assertEqual(proc.returncode, 2)
