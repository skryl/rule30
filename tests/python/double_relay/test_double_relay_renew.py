"""Source transitions and direct full-column trials for conditional refills."""
from itertools import product
import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.badge.double_relay_badge import instructions, label, read
from research.double_relay.renew.double_relay_renew import (LABELS, PERIOD, cycle, diagnostic, install, observe,
                                passes, reference)
from research.general.orbits.orbits import EXE


class Route(unittest.TestCase):
    def test_every_table(self):
        for route in product(LABELS, repeat=4):
            first, later = cycle("10", route), cycle("01", route)
            plan = first+later*4
            frames = [instructions(m, move, n) for (m, move), (n, _) in
                      zip(plan, plan[1:]+later[:1])]
            for i, pair in enumerate(LABELS[1:], 1):
                q = label(first[0][0], i)
                result = []
                for hold, row, go in frames:
                    self.assertEqual(hold[q], q)
                    y = row[q]
                    bit = read(q, y)
                    result.append("-" if bit is None else str(bit))
                    q = go[y]
                self.assertEqual("".join(result), reference("10", "01", len(plan), pair, route))

    def test_dates(self):
        self.assertEqual(diagnostic(1, 1, "occupancy"), (296129, -303))
        self.assertEqual(diagnostic(1, 0, "A"), (79455, -301))
        self.assertEqual(diagnostic(1, 0, "B"), (99153, -301))
        self.assertEqual(reference("", "", 16, "11"), "1010111100010110")

    def test_invalid(self):
        for args in [("0", "", 1), ("", "", 0), ("0", "x", 1), ("", "", 1, ("1",)*4)]:
            with self.assertRaises(ValueError):
                list(passes(*args))
        with self.assertRaises(ValueError):
            diagnostic(0, 0, "C")
        with self.assertRaises(ValueError):
            install("", "", 1, "0")


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_fresh(self):
        for z, edit, expected, occupied in [
                ("11", None, "10101111100010110", "1"*17),
                ("11", "A", "101011011001010--", "1"*15+"00"),
                ("11", "B", "101011101010000--", "1"*15+"00"),
                ("01", None, "011011011001010--", "1"*15+"00"),
                ("11", "occupancy", "101011111000101--", "1"*16+"0"),
                ("01", "occupancy", "01101101100101010", "1"*15+"01")]:
            with self.subTest(z=z, edit=edit):
                point = diagnostic(1, int(edit == "occupancy"), edit) if edit else None
                trace = observe(install("1", "0", 17, z), flip=point)
                self.assertEqual([t for t, _ in trace.hits], [19201+PERIOD*i for i in range(17)])
                self.assertEqual(trace.text, expected)
                self.assertEqual(trace.occupied, occupied)
                self.assertEqual(trace.first, 314671 if "-" in expected else None)
                if edit == "occupancy":
                    self.assertEqual(trace.contact[15], z[0])

    @unittest.skipUnless(os.getenv("RENEW_FULL") == "1", "set RENEW_FULL=1 for later rounds")
    def test_later(self):
        route = ("10", "01", "00", "")
        trace = observe(install("", "", 30, "10", route=route))
        self.assertEqual(trace.text, reference("", "", 30, "10", route))
        self.assertEqual(trace.first, 28*PERIOD+19201)
        trace = observe(install("1", "0", 32), flip=diagnostic(1, 1, "B"))
        self.assertEqual(trace.text, reference("1", "0", 20, "11")+reference("0", "0", 12+5, "10")[5:])
        self.assertEqual(trace.first, 30*PERIOD+19201)


if __name__ == "__main__":
    unittest.main()
