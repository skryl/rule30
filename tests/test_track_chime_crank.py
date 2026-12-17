import unittest

from research.general.orbits.orbits import EXE
from research.track_chime.crank.track_chime_crank import (HEADER, START, contact, core, digits, install,
                               layout, outcome, replay, sweep)


class CrankTests(unittest.TestCase):
    def test_alignment(self):
        self.assertEqual(layout(0), (4096, 8, 59516, 59595, 88, 203668))
        for m in range(5):
            n, k, pin, marker, t, arrival = layout(m)
            self.assertGreater(n, 451*k+31)
            self.assertGreaterEqual(k, m+8)
            self.assertEqual(pin+t, marker+k+1)
            self.assertEqual(marker % 137, 0)
            self.assertEqual((marker+k) % 19, 0)
            self.assertEqual((arrival*25-95) % 137, 0)
            self.assertEqual((n % 12, n % 137), (4, 123))

    def test_support(self):
        n, k, pin, marker, _, _ = layout(0)
        x, y = install(0), install(1)
        self.assertEqual((x.left, x.right), (y.left, y.right))
        diff = [i+HEADER for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b]
        self.assertGreater(len(diff), 1)
        self.assertGreaterEqual(min(diff), marker-461*k)
        self.assertEqual(max(diff), pin)
        self.assertEqual([i for i in diff if (i-START) % n == 0], [pin])

    def test_selection(self):
        for b in (0, 1):
            p, word = 0, digits(b)
            for _ in range(12):
                p, word = sweep(p, word)
            self.assertEqual((p, word), (0, core(b)))
            for _ in range(6+b):
                p, word = sweep(p, word)
            self.assertEqual((p, word), (1, "0001001000") if b else (0, "0"))
            self.assertEqual(outcome(b), not b)

    def test_contact(self):
        self.assertEqual(contact()[1:], (88, 59604))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_station(self):
        for b in (0, 1):
            for toggle in (False, True):
                self.assertEqual(replay(b, toggle=toggle)[1], None if b ^ toggle else 203715)


if __name__ == "__main__":
    unittest.main()
