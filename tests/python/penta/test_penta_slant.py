from itertools import product
from unittest import TestCase, main, skipUnless

from research.hidden_tile.balance import hidden_tile_balance as balance
from research.general.orbits.orbits import EXE
from research.penta.slant.penta_slant import (TABLE, WIDTH, check_pin, classify, exchange, fault, layout,
                         replay, slots, source, terminal)
from research.general.rule30.rule30 import words


class SlantSource(TestCase):
    def test_both_thresholds_and_blank_positions(self):
        for u, v in product(words(4), repeat=2):
            t, halts = terminal(source(u, v))
            self.assertEqual(halts, classify(u, v))
            if not halts:
                trial = list(TABLE.states(source(u, v), t+2))
                self.assertEqual(trial[-1], (0, "1010"))
            plan = layout(u, v)
            self.assertEqual(terminal(plan.source)[1], u.count("1") < v.count("1"))

    def test_deep(self):
        for m in range(2, 9):
            n = 2**m
            for a, b in (("0", "1"), ("1", "0")):
                v = layout(a*n, b*n).source
                for _ in range(m+1):
                    self.assertGreaterEqual(v.count("1"), 2)
                    v = list(TABLE.states(v, len(v)))[-1][1]

    def test_inputs(self):
        with self.assertRaises(ValueError):
            layout("bad", "11")
        with self.assertRaises(ValueError):
            fault("11", "11")


@skipUnless(balance.PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
class SlantPhysical(TestCase):
    def test_all_visits(self):
        a, b = replay("0", "1", all_seams=True), replay("1", "1")
        self.assertEqual((a.first_hit, a.cutoff), (53856, 54026))
        self.assertEqual(a.generated, "100100010010010")
        self.assertIsNone(b.first_hit)
        self.assertFalse(b.halts)

    def test_independent_pins(self):
        plan = layout("0", "1")
        base = plan.build()
        for i, (s, key) in enumerate(zip(slots(plan), plan.packets[plan.gap:])):
            j = s.ray-base.start
            self.assertEqual(base.data[j:j+WIDTH], balance.BLOCKS[int(key)])
            check_pin(base, s)
            if i in (0, len(plan.left)):
                self.assertIsNone(exchange(plan, s))

    def test_runtime_tie(self):
        plan = layout("1", "1")
        s = next(slots(plan))
        self.assertEqual(exchange(plan, s), 53856)


if __name__ == "__main__":
    main()
