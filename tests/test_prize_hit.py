"""Cross-check the parity-prefix search against direct integer iteration."""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from prize_boundary import advance, check_hits

ROOT = Path(__file__).resolve().parents[1]
COMPILER = shutil.which("g++") or shutil.which("clang++")


@unittest.skipUnless(COMPILER, "requires g++ or clang++")
class PrizeHit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.program = Path(directory.name) / "prize_hit"
        subprocess.run([COMPILER, "-std=c++17", "-O2", str(ROOT / "prize_hit.cpp"),
                        "-o", str(cls.program)], check=True)

    def search(self, bits, ticks):
        output = subprocess.check_output(
            [self.program, "--bits", str(bits), "--ticks", str(ticks)], text=True)
        return dict(field.split("=") for field in output.split())

    def test_record(self):
        result = self.search(20, 126)
        self.assertEqual(result, {
            "bits": "20", "ticks": "126", "positives": "1048575",
            "prefix_survivors": "17711", "status": "complete",
            "max_hit": "50", "witness": "525370",
        })

    def test_direct(self):
        for bits, ticks in ((1, 6), (8, 27), (12, 126)):
            expected = check_hits(bits, ticks)
            self.assertIsNone(expected.first_survivor)
            result = self.search(bits, ticks)
            self.assertEqual(result["status"], "complete")
            self.assertEqual(int(result["max_hit"]), expected.latest)
            self.assertEqual(int(result["witness"]), expected.witness)

    def test_incomplete(self):
        for bits, ticks in ((1, 5), (8, 7), (8, 22)):
            survivors = []
            for z in range(1, 1 << bits):
                value = z
                for _ in range(ticks + 1):
                    if value % 4 == 0:
                        break
                    value = advance(value)
                else:
                    survivors.append(z)
            result = self.search(bits, ticks)
            self.assertEqual(result["status"], "unresolved")
            self.assertEqual(int(result["survivors"]), len(survivors))
            self.assertEqual(int(result["first_survivor"]), min(survivors))
            self.assertNotIn("max_hit", result)

    def test_large_witnesses(self):
        for width, z, expected in ((39, 407824708417, 109), (42, 2789429815573, 123)):
            self.assertLess(z, 1 << width)
            for _ in range(expected):
                self.assertNotEqual(z % 4, 0)
                z = advance(z)
            self.assertEqual(z % 4, 0)

    def test_limits(self):
        for bits, ticks in ((0, 30), (64, 126), (12, 10), (20, 127), ("1x", 10)):
            proc = subprocess.run([self.program, "--bits", str(bits), "--ticks", str(ticks)],
                                  capture_output=True)
            self.assertEqual(proc.returncode, 2)
