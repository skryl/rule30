import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from research.flare.inverter.flare_inverter import TICK
from research.flare.pin.flare_pin import KEY, place
from research.flare.tidepool.flare_tidepool import install, prefix as slow
from research.general.orbits.orbits import first, sample
from research.penta.match_tide.penta_match_tide import DATE, compile_helper, observations, payload, pool, prefix


class MatchTide(unittest.TestCase):
    def test_native_columns(self):
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/"columns"
            compile_helper(exe)
            for t in [2, 4, 6, 8, 13, 169, 959]:
                y = prefix(t, exe)
                x = slow(t)
                for j in range(min(y.start, x.start)-143, place(t)+2):
                    self.assertEqual(x[j], y[j])
                self.assertEqual(y.start+len(y.data), place(t)+2)
            with self.assertRaises(ValueError):
                prefix(10, exe)

    def test_the_same_early_flip_on_both_rows(self):
        # Small restart at tick 11. A flip on tick 1, site 18 is
        # beyond the eleven-phase reset boundary (8+10).
        t = 57
        a = place(t)
        start = a+2
        west = slow(t)
        for raw in ("10", "01"):
            x = install(west, payload(raw))
            for flip in (False, True):
                f1 = (1, 18) if flip else None
                f2 = (1, start+10) if flip else None
                _, (value,) = sample(pool(raw), [(t, 6, 1)], flip=f1)
                _, (word,) = sample(x, [(t, a-9, 10)], flip=f2)
                self.assertEqual(word, KEY+value)
                due = t+2*a-3
                _, seen = first(x, "00", due, site=2, flip=f2, vertical=True)
                self.assertEqual(seen, due if value == "1" else None)

    def test_geometry(self):
        self.assertEqual((DATE % 11, TICK % 11), (2, 1))
        self.assertEqual((place(DATE), place(DATE)+2+TICK), (16015976, 16113098))
        self.assertEqual(DATE+2*place(DATE)-3, 32532440)
        self.assertEqual(observations(2*TICK, search=True), ())
        self.assertEqual(sum(a != b for a, b in zip(pool("10").data, pool("01").data)), 10)
        with self.assertRaises(ValueError):
            observations(TICK)


if __name__ == "__main__":
    unittest.main()
