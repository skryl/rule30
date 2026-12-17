from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.copper_guard.two.copper_guard_two import BOARD, PROGRAM, common, scan, strip, verify
from research.compass_queue.mask.compass_queue_mask import words


class TestGuardTwo(TestCase):
    def test_generated(self):
        for width in range(1, 6):
            for word in words(width):
                for mask in ("1", "010", "101"):
                    case = scan(word, mask)
                    self.assertEqual(case.output, "11"*(word.count("1")*mask.count("1"))+"00")
                    self.assertEqual(case.read-case.arrival, 1 << (3*len(case.original)))
                    states = list(PROGRAM.states(case.output, 32))
                    self.assertEqual(bool(states[-1][1]), "1" in word)

    def test_timing(self):
        self.assertEqual(BOARD.header, "111011010011")
        self.assertEqual(BOARD.P, 16384)
        self.assertEqual([scan(w).read for w in words(2)],
                         [9746139, 618444379, 618444505, 39575139929])

    def test_reject(self):
        for bits, mask in (("", "1"), ("0", "000"), ("2", "1"), ("00", "01a")):
            with self.assertRaises(ValueError):
                scan(bits, mask)

    @skipUnless(which("g++"), "needs a C++ compiler for the uninterrupted replay")
    def test_compiled(self):
        source = Path(__file__).resolve().parents[3]/"native/copper_guard_two.cpp"
        with TemporaryDirectory() as folder:
            binary = Path(folder)/"two"
            run(["g++", "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
            ray, clocks = strip(1, binary)
        self.assertEqual(ray, -59)
        verify(ray, clocks, "auto")
        cases, date = common(1, clocks)
        self.assertEqual(date, 16789504)
        for bits, case in cases.items():
            self.assertEqual(clocks[(case.base+date) % len(clocks)], bits)
            self.assertGreater(date, case.read)
