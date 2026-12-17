import unittest

from research.compass.tally.compass_tally import evolve
from research.flare.inverter.flare_inverter import build as single, source
from research.flare.pin.flare_pin import KEY
from research.flare.three.flare_three import DUE, SHIELD, SITE, START, TICK, ambient, build, location
from research.general.orbits.orbits import first, sample


class Three(unittest.TestCase):
    def test_terminal_and_causal_chain(self):
        for t, z in ((0, 0), (1, 5), (4, 0), (7, 193), (29, 172903)):
            for depth in (1, 2, 3, 4):
                x = build(z, t, depth)
                a = location(t, depth)
                if depth == 1:
                    self.assertEqual(x, single(z, t))
                lo = x.start-t-depth-1
                j = a-depth-9
                high = (evolve(z, t) ^ depth) & 1
                due = t+2*a-depth-3
                for flip in (None, (t, a)):
                    windows = [(t+depth, lo, j-lo), (t+depth, j, 10)]
                    _, (west, word) = sample(x, windows, flip=flip)
                    self.assertEqual(west, ambient(t+depth, lo, j-lo))
                    final = high ^ int(flip is not None)
                    self.assertEqual(word, KEY+str(final))
                    _, seen = first(x, "00", due, site=2, vertical=True, flip=flip)
                    self.assertEqual(seen, due if final else None)

    def test_match_geometry(self):
        self.assertEqual((SITE, START, DUE), (3108149, 3011029, 6313412))
        self.assertEqual((38+SHIELD+39*(TICK+3)) % 143, 57)
        self.assertEqual((source("10") ^ source("01")).bit_count(), 10)
        self.assertEqual((38+SITE-12+39*(TICK+3)) % 143, 83)
        for raw in ("10", "01"):
            self.assertEqual(evolve(source(raw), TICK) & 1, int(raw == "01"))

    def test_invalid(self):
        for args in [(-1, 1), (1, -1), (1, 2, 0), (3, 9, -2)]:
            with self.assertRaises(ValueError):
                build(*args)


if __name__ == "__main__":
    unittest.main()
