"""Variable-length population instructions, contact sensitivity and clocking."""

from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row
from research.general.orbits.orbits import sample
from research.general.grid_revisit import grid_revisit_station as station


class Adapter(unittest.TestCase):
    def test_both_values_on_all_relevant_suffixes(self):
        # Five ticks have radius five. The checked packets end at site -2 or -1.
        for b in (0, 1):
            packet = station.home.packet(5 if b else 7)
            for v in range(16):
                row = Row(station.ADAPTER + str(b) + f"{v:04b}", -16)
                _, result = sample(row, [(5, -11, len(packet))], backend="python")
                self.assertEqual(result, [packet])

    def test_unrestricted_equality_compiler(self):
        for bits in ("", "00", "01", "11", "0110101"):
            for k, op, default, b in product(range(4), station.turn.COMMANDS, (0, 1), (0, 1)):
                a = station.equality(bits, k, op, default)
                self.assertGreaterEqual(a.word.count("1"), a.floor)
                keep, negate = station.turn.COMMANDS[a.op]
                value = (a.word.count("1") + ((keep & b) ^ negate) > a.floor) ^ a.invert
                keep, negate = station.turn.COMMANDS[op]
                self.assertEqual(value, ((keep & b) ^ negate) if bits.count("1") == k else default)

    def test_geometry(self):
        for n in (0, 1, 2, 99, 1000):
            for k in (0, n):
                a = station.Job("1"*n, k)
                self.assertEqual(a.port + a.length, 5763)
                self.assertEqual(69 + a.cut + 12022 + 10*a.length, a.duration)
        with self.assertRaises(ValueError):
            station.replay([station.Job("000", 1)])


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Station(unittest.TestCase):
    def test_delayed_decisions(self):
        jobs = (station.Job("1010", 2, "I", True), station.Job("100", 1, "N"),
                station.Job("1101", 2))
        for b in (0, 1):
            _, visits, result = station.replay(jobs, b, right="110111010")
            self.assertEqual([v.state for v in visits], [b, 1-b, b])
            self.assertEqual([v.result for v in visits], [b, b, 1])
            self.assertEqual(result, 1)
        self.assertEqual(station.install(jobs, 0).data[:-1], station.install(jobs, 1).data[:-1])

    def test_first_measurement_controls_next(self):
        jobs = (station.Job("1001", 2, "N"), station.Job("111000", 3))
        _, before, result = station.replay(jobs)
        _, after, changed = station.replay(jobs, toggle=0)
        self.assertEqual((before[1].result, result), (1, 1))
        self.assertEqual((after[1].result, changed), (0, 0))
        self.assertEqual(before[0], after[0])

    def test_matching_and_failing_equality(self):
        jobs = (station.equality("10", 1, "N", 0), station.equality("0", 1, "I", 0))
        _, visits, result = station.replay(jobs)
        self.assertEqual((visits[1].state, result), (1, 0))

    def test_constant_control_and_empty_word(self):
        _, visits, result = station.replay([station.Job("", 0, "0"), station.Job("", 0, "1")], 1)
        self.assertEqual([v.result for v in visits], [0, 1])
        self.assertEqual(result, 1)


if __name__ == "__main__":
    unittest.main()
