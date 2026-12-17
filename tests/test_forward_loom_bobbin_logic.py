import unittest
from itertools import product
from pathlib import Path
from subprocess import check_output

from research.forward_loom_bobbin.logic.forward_loom_bobbin_logic import (
    P, X, Y, Z, PROGRAM, logic, memory, prepare, tape, tap,
)

SEARCH = Path(__file__).resolve().parents[1] / "bobbin_search"


class BobbinTests(unittest.TestCase):
    def test_independent_records(self):
        for size in range(1, 7):
            outputs = set()
            for w in product("01", repeat=size):
                dates, values = zip(*memory("".join(w), 3))
                bits = tuple(map(int, w))
                self.assertEqual(values, bits+tuple(1-i for i in bits)+bits)
                self.assertEqual(tuple(sorted(set(dates))), dates)
                outputs.add(values)
            self.assertEqual(len(outputs), 1 << size)

    def test_nand(self):
        for bits, end in zip(("00", "01", "10", "11"), (23, 28, 33, None)):
            states = list(PROGRAM.states(prepare("AB0", bits), 40))
            if end is None:
                self.assertEqual(states[0], states[5])
                self.assertTrue(all(w for _, w in states))
            else:
                self.assertEqual((len(states)-1, states[-1][1]), (end, ""))

    def test_live_nor(self):
        for a, b in product("01", repeat=2):
            q, tick, out = logic(a+b)
            self.assertEqual(out, int(a+b == "00"))
            self.assertTrue(all(q))
            self.assertEqual(q[80], "010"+(Y if out else X)+"0")
            self.assertEqual(q[83], (Y if out else X)+"0"+Y)
            self.assertEqual(q[84][:2], str(1-out)+str(out))
            self.assertEqual(q[86], "000"+Y+(P if out else Z))
            self.assertGreater(tick, 0)

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            prepare("AA", "11")
        with self.assertRaises(ValueError):
            tape("210")
        with self.assertRaises(ValueError):
            tap("00", 0, "000")
        with self.assertRaises(ValueError):
            memory("", 2)

    @unittest.skipUnless(SEARCH.is_file(), "make bobbin_search to reproduce the search")
    def test_search(self):
        native = check_output([SEARCH], text=True)
        self.assertEqual(native, check_output([SEARCH, "--scalar"], text=True))
        layout, _, t, _, _, _, i, *answers = native.split()
        self.assertEqual((layout, int(t), int(i)), ("A1011B0", 80, 3))
        for x, y in product((0, 1), repeat=2):
            states = list(PROGRAM.states(prepare(layout, f"{x}{y}"), int(t)))
            self.assertEqual(states[-1][1], answers[x*2+y])
