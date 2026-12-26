from itertools import product
from os import environ
from unittest import TestCase, skipUnless

from research.general.complexity import dot_program as dot
from research.general.orbits.orbits import EXE


class ProgramTest(TestCase):
    def test_cards(self):
        self.assertEqual(len(dot.cards()), 256)
        self.assertEqual(len(set(dot.cards())), 256)
        for p, d in dot.cards():
            self.assertLess(p, 2**53)
            self.assertLess(d, 2**16)

    def test_all_local_tables(self):
        self.assertEqual(dot.messages(range(4)), [1, 1, 3, 1, 7, 1, 1, 3])
        for a, b, c, d in product(range(2), repeat=4):
            self.assertEqual(dot.emit(a, b, c, d, 0), d ^ (a & (b == c)))
            for w in range(8):
                self.assertEqual(dot.emit(a, b, c, d, w), dot.emit(a, b, c, d, w+8))

    def test_reject(self):
        with self.assertRaises(ValueError):
            dot.messages([4])
        with self.assertRaises(ValueError):
            dot._load("00", "0", "", "0")
        with self.assertRaises(ValueError):
            dot.program("", "", "", 256)

    @skipUnless(EXE.is_file(), "build orbit_fast for physical checks")
    def test_reordered(self):
        p = dot.Panel(0, 1, 1, 1, 0)
        for word, a, b, k in [("", "", "", 0), ("00", "01", "10", 0),
                              ("10", "01", "11", 2), ("011", "011", "110", 3)]:
            _, total, taps, trace = dot.replay(word, a, b, p)
            self.assertEqual(total, k)
            self.assertEqual(taps, (0, 0, 1) if k else (1, 1, 0))
            self.assertEqual(len(trace), 12)
            self.assertEqual(trace[0][0], taps[2])

    @skipUnless(EXE.is_file(), "build orbit_fast for physical checks")
    def test_command_stream(self):
        for ops in ([], [2, 1, 2, 3, 1, 0], list(range(4))*64):
            for j in range(2):
                _, t, a, states = dot.scroll("0", "1", str(j), ops)
                self.assertEqual((t, a), (9669, 1078))
                current = j
                expected = [j]
                for entry in ops:
                    current = (entry >> (1-current)) & 1
                    expected.append(current)
                self.assertEqual(states, expected)
        for word in ("00000000", "10001001"):
            _, _, _, states = dot.scroll(word, "010", "101", [1, 2, 2])
            self.assertEqual(states[0], int("1" in word))

    @skipUnless(EXE.is_file(), "build orbit_fast for physical checks")
    def test_binary_programs(self):
        for a, b in product(range(2), repeat=2):
            for g in range(16):
                _, _, states = dot.pair_program("", "1", str(a), b, [g])
                t = (g >> (a+2*b)) & 1
                self.assertEqual(states, [(a, b), (t, b if g.bit_count() % 2 == 0 else 0)])
            _, end, states = dot.pair_program("0", "1", str(a), b, [6, 5, 9, 10]*64+[8])
            self.assertEqual(end, 11735)
            self.assertEqual(states[-2:], [(a, b), (a & b, 0)])
            self.assertTrue(all(y == b for _, y in states[:-1]))
        self.assertEqual(dot.pair_program("", "", "", 1, [])[2], [(0, 1)])

    @skipUnless(EXE.is_file(), "build orbit_fast for physical checks")
    def test_independent_slots(self):
        inputs = ("101", "010")
        reference = dot.load_stream("101", *inputs, [0, 2, 1, 3]).row
        for arg in range(2):
            for j in range(3):
                changed = list(inputs)
                word = changed[arg]
                changed[arg] = word[:j]+str(1-int(word[j]))+word[j+1:]
                row = dot.load_stream("101", *changed, [0, 2, 1, 3]).row
                self.assertEqual((row.start, row.left, row.right),
                                 (reference.start, reference.left, reference.right))
                base = 2838+3533*j+1526*arg
                diffs = [-2-i-row.start for i, (x, y) in
                         enumerate(zip(reference.data, row.data, strict=True)) if x != y]
                self.assertTrue(diffs)
                self.assertTrue(all(base <= i < base+763 for i in diffs))

    @skipUnless(EXE.is_file(), "build orbit_fast for physical checks")
    def test_shared_schedule(self):
        codes = range(256) if environ.get("RULE30_PROGRAM_WIDE") == "1" else (0, 102, 153, 255)
        for code in codes:
            lo = dot.four("0", "1", "0", code)
            hi = dot.four("0", "1", "1", code)
            self.assertEqual(lo[:2], hi[:2])
            for j, run in enumerate((lo, hi)):
                self.assertEqual(run[2][0], j)
                for r in range(4):
                    self.assertEqual(run[2][r+1], (code >> (7-2*r-run[2][r])) & 1)
