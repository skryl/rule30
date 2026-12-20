from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat import (
    computed, direct, gate, visits,
)
from research.general.orbits.orbits import sample


def triples():
    return map("".join, product("01", repeat=3))


def truth(a, bdc):
    b, d, c = map(int, bdc)
    return f"{a}{b}{a^d}{c ^ (b & (1 ^ a ^ d))}"


class TestBeat(TestCase):
    def test_every_visit(self):
        for i in (0, 1, 4):
            n = 16+152*i
            for bdc in triples():
                row = direct(i, bdc)
                self.assertEqual(len(row.data), n+24)
                self.assertEqual((row.left, row.right), ("0", "0"))
                events = visits(row, n, i)[1]
                for j, e in enumerate(events):
                    a = int(j < i)
                    self.assertEqual((e.at, e.site), gate(j, n))
                    self.assertEqual(e.active, str(a))
                    self.assertEqual(e.outputs, truth(a, bdc))
                    changed = visits(row, n, j, edit=j)[1]
                    self.assertEqual(changed[:-1], events[:j])
                    if bdc[1] == "1":
                        self.assertEqual(changed[-1].outputs[3], truth(1-a, bdc)[3])
                if i == 1:
                    self.assertEqual(visits(row, n, i, backend="python")[1], events)

    def test_computed(self):
        for m in (1, 3):
            n = 1448+1216*m
            last = 10+8*m
            for huv in triples():
                g = int(huv.count("1") >= 2)
                for bdc in triples():
                    row = computed(m, huv, bdc)
                    self.assertEqual(len(row.data), n+24)
                    self.assertEqual(sample(row, [(450, -225, 1)])[1], [str(g)])
                    i = last+m*(1-g)
                    events = visits(row, n, i)[1]
                    self.assertEqual(events[last].outputs, truth(1-g, bdc))
                    self.assertEqual(events[i].outputs, truth(0, bdc))
                    self.assertEqual("".join(e.active for e in events), "1"*i+"0")

    def test_invalid(self):
        for bad in ("00", "012"):
            with self.assertRaises(ValueError):
                direct(0, bad)
            with self.assertRaises(ValueError):
                computed(1, bad, "000")
        with self.assertRaises(ValueError):
            direct(-1)
        with self.assertRaises(ValueError):
            computed(0, "000", "000")
        with self.assertRaises(ValueError):
            visits(direct(0), 16, 0, edit=1)
        with self.assertRaises(ValueError):
            gate(-1, 16)
