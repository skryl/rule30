import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_majority_rotor as r
from research.general.orbits.orbits import EXE


class RotorTest(unittest.TestCase):
    def test_pins(self):
        self.assertEqual(r.layout("").pins, (413, 215, 17))
        base = r.layout("").template
        for ops in ("", "CP", "PCPCCPP"):
            design = r.layout(ops)
            blank = design.template
            self.assertEqual(blank.left, base.left)
            self.assertEqual((blank.start, len(blank.left), blank.right), (-15, 500, "0"))
            self.assertEqual(len(blank.data), 682+sum(r.WIDTH[c] for c in ops))
            self.assertEqual(len(set(design.pins)), len(ops)+3)
            for i, p in enumerate(design.pins):
                bits = "0"*i+"1"+"0"*(len(ops)+2-i)
                row = design.load(bits[:3], bits[3:])
                self.assertEqual(row, r.prepare(ops, bits))
                self.assertEqual(row[p], 1)
                self.assertEqual([row.start+j for j, (a, b) in enumerate(
                    zip(blank.data, row.data)) if a != b], [p])
            ones = "1"*(len(ops)+3)
            self.assertEqual(design.load("111", ones[3:]), r.prepare(ops, ones))
        with self.assertRaises(ValueError):
            r.layout("x")
        with self.assertRaises(ValueError):
            r.layout("P").load("101", "")

    def replay(self, state, ops, inputs, visits, backend="auto"):
        row = r.layout(ops).load(state, inputs)
        _, actual = r.observe(row, ops, visits, backend=backend)
        self.assertEqual([(v.state, v.count, v.test) for v in actual],
                         list(r.model(state, ops, inputs, visits)))
        return row, actual

    def test_python(self):
        self.replay("111", "PCC", "010", 2, "python")

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_truth_tables(self):
        for state, op, bit in product(r.MARKERS, "CP", "01"):
            self.replay(state, op, bit, 2)

    def test_cross(self):
        ops = "CPPCPCCPC"
        for state in ("010", "011", "110"):
            self.replay(state, ops, "010101011", 4)

    def test_live_test(self):
        for state in ("010", "110"):
            row, live = self.replay(state, "", "", 8)
            g = int(state == "010")
            for k, visit in enumerate(live):
                self.assertEqual(visit, r.Visit(state, 3+g*k, g, (
                    454+(336+12*g)*k, 439+(-164+12*g)*k)))
            for t in (0, 4):
                tick, site = live[t].contact
                _, trial = r.observe(row, "", 8, flip=(tick, site))
                self.assertEqual(trial[:t+1], live[:t+1])
                b = 1-g
                for j, later in enumerate(trial[t+1:], start=1):
                    self.assertEqual(later, r.Visit(
                        "010" if b else "110", live[t].count+j*b, b,
                        (tick+j*(336+12*b), site+j*(-164+12*b))))

    def test_rewrite_with_fresh_bit(self):
        for state, bit in product(("010", "110"), "01"):
            row, live = self.replay(state, "C", bit, 2)
            _, changed = r.observe(row, "C", 2, flip=live[0].contact)
            self.assertEqual(changed[1].state, str(live[0].test)+"1"+bit)
            self.assertEqual(changed[1].count+live[1].count, 7)


if __name__ == "__main__":
    unittest.main()
