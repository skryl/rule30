import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.penta_toll_swift.switch.penta_toll_swift_switch import (
    ADDR, PACKETS, bits, branches, install, latch, program, replay,
)


class SwitchGateTests(unittest.TestCase):
    def test_single_cell_packets(self):
        self.assertEqual(latch(0)[:-1], latch(1)[:-1])
        self.assertEqual(latch(0)[7] + latch(1)[7], "01")
        for c, b in product(range(2), repeat=2):
            row = Row(bits(PACKETS[ADDR["low"][2*(1-c)+1-b]], 8))
            literal, carry, output = sample(row, [(1, 5, 1), (2, 3, 1), (2, 5, 1)], "python")[1]
            self.assertEqual((literal, carry, output), (str(b), str(c & b), str(c ^ b)))

    def test_loader_depends_only_on_literal_choices(self):
        left, right = program("0010", 3), program("0110", 3)
        self.assertEqual(len(left), 18)
        self.assertEqual([j for j, (a, b) in enumerate(zip(left, right)) if a != b], [3])
        self.assertEqual(right[6:], program("10", 3))

    def test_westbound_gate_against_full_cone(self):
        for c in (0, 1):
            row = Row("0"*80+latch(c), -80)
            gates = branches(row, 11)
            self.assertEqual([g.digit for g in gates], list(range(1, 11)))
            for g in gates:
                for source, t in enumerate((g.zero_tick, g.one_tick)):
                    raw, later = sample(row, [(t, g.ray+t-2, 3), (t+1, g.ray+t-1, 1)], "python")[1]
                    self.assertEqual(raw, f"{g.west}0{source}")
                    self.assertEqual(later, str(g.west ^ source))

    def test_invalid(self):
        for operation in (lambda: program("2", 0), lambda: program("0", -1),
                          lambda: install(-1, ""), lambda: replay(0, "0", flip=2),
                          lambda: branches(Row("1"), 3)):
            with self.assertRaises(ValueError):
                operation()


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class SwitchOrbitTests(unittest.TestCase):
    def test_one_digit_with_return(self):
        high = install(1, "1")
        low = install(0, "1")
        self.assertEqual(high.data[:-1], low.data[:-1])
        self.assertEqual(high[7], 1-low[7])
        self.assertEqual(len(branches(high, 13)), 12)
        positive = replay(1, "1")
        self.assertEqual(positive.generated, "01")
        self.assertEqual(positive.at_seven, "11")
        self.assertEqual(positive.alarms, (358920, 497994))
        negative = replay(0, "1", full=False)
        self.assertEqual(negative.generated, "10")
        self.assertEqual(negative.alarms, ())
        changed = replay(1, "1", flip=1)
        self.assertEqual(changed.at_seven, "11")
        self.assertEqual(changed.at_five, "10")
        self.assertEqual(changed.generated, "00")
        self.assertEqual(changed.alarms, ())

    def test_stop_before_zero(self):
        result = replay(1, "10", 0, full=False)
        self.assertEqual(result.at_seven, "110")
        self.assertEqual(result.generated, "010")
        self.assertEqual(result.alarms, ())
