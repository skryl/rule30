"""Check both independent alarm columns and the self-timed live frames."""
from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.lamp.double_relay_lamp import (CYCLE, IDENTITY, ONE, install, instructions,
                               label, labels, observe, program, renew, rises)
from research.double_relay.renew.double_relay_renew import reference
from research.double_tape_pent.five_read.double_tape_pent_five_read import column, events
from research.general.orbits.orbits import EXE


class Sender(unittest.TestCase):
    def test_tables(self):
        for m, following in product(range(16), repeat=2):
            move = (0, 3, 4, 0, 1)
            first, second, last = instructions(m, move, following)
            self.assertEqual(first, IDENTITY)
            self.assertEqual(sorted(second), list(IDENTITY))
            for q in IDENTITY:
                x = label(m, q)
                y = second[x]
                self.assertEqual(x == 0, q == 0)
                self.assertEqual(y == 0, q == 0)
                self.assertEqual(x == y, q == 0)
                if q:
                    self.assertEqual(int((x, y) in ONE), (m >> (4-q)) & 1)
                self.assertEqual(last[y], label(following, move[q]))

    def test_invalid(self):
        for reader in (labels, rises):
            with self.assertRaises(ValueError):
                list(reader("0112"))
        with self.assertRaises(ValueError):
            install(program(0), 1)
        with self.assertRaises(ValueError):
            renew("1", "", 9)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_cycle(self):
        for q, heads, n in [(0, "", 0), (1, "01101101", 8), (2, "110100", 6),
                            (3, "100", 3), (4, "00", 2)]:
            trace = observe(install(program(8), q))
            self.assertEqual(trace.heads, tuple((19698*i+14834, int(b)) for i, b in enumerate(heads)))
            hits = range(max(1, 3*n), 24)
            self.assertEqual(trace.raw, tuple(6566*j+1253 for j in hits))
            self.assertEqual(trace.empty, tuple(6566*j+1702 for j in hits))

    def test_guard(self):
        part = install(program(4), 3)
        bits = column(part.row, part.end)
        old = list(events(bits))
        actual = list(labels(bits))
        self.assertEqual([(t, z) for t, _, z in actual if z is not None], old)
        self.assertEqual([(t+4367, q) for t, q, _ in actual if q is not None], old[1:])

    def test_generated(self):
        trace = observe(install(renew("1", "0", 16), 1))
        expected = reference("1", "0", 15, "01")
        self.assertEqual(trace.heads, tuple((19698*i+14834, int(b)) for i, b in enumerate(expected)))
        self.assertEqual(trace.raw[0], 296723)
        self.assertEqual(trace.empty[0], 297172)


if __name__ == "__main__":
    unittest.main()
