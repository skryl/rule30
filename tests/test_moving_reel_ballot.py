import itertools
import unittest

from research.moving_reel.ballot.moving_reel_ballot import encode, replay, stream
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import words


class BallotTests(unittest.TestCase):
    def test_short(self):
        for n in range(4):
            for s in itertools.product(".01", repeat=n):
                slots = "".join(s)
                _, hit, _ = replay(slots, "python")
                expected = 143*slots.index("0")+163 if slots.lstrip(".").startswith("0") else None
                self.assertEqual(hit, expected)

    def test_deck(self):
        for u in words(7):
            for site in (0, 1, 3):
                slots = stream(u, site)
                v = u
                while v and len(v) % 2 == 0:
                    v = v[::2]
                    self.assertEqual(slots, "."+stream(v, site))
                    slots = slots[1:]
                if v:
                    self.assertEqual(slots[0], (v[::2]+"0000")[site])

    def test_physical_step(self):
        for slots in ("0", "10", "..10", "1011"):
            x = encode("."+slots)
            y = encode(slots)
            window = (-143*len(slots)-150, 50)
            lo, hi = window
            self.assertEqual(sample(x, [(143, lo, hi-lo)], "python")[1],
                             ["".join(str(y[j]) for j in range(lo, hi))])

    def test_rejection(self):
        _, hit, pins = replay("...1.01.0", full=True)
        self.assertIsNone(hit)
        self.assertEqual(pins[-1], "110")
        self.assertEqual(replay("...0.01.0")[1], 592)

    def test_change(self):
        for slots in ("0", "..00", "...01.0"):
            t = 143*slots.index("0")+132
            z = encode(slots)
            self.assertEqual(first(z, "0011", t+31, "python", site=-2)[1], t+31)
            self.assertIsNone(first(z, "0011", t+500, "python", site=-2, flip=(t, 9))[1])

    def test_reject(self):
        with self.assertRaises(ValueError):
            encode("x")
        with self.assertRaises(ValueError):
            stream("0", -1)
