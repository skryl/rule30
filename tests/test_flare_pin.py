import unittest

from research.flare.pin.flare_pin import KEY, certificates, place, prepare, run, step, visit
from research.general.orbits.orbits import first, sample
from research.penta.visits.penta_visits import table


class Pin(unittest.TestCase):
    def test_masks(self):
        self.assertEqual(certificates(), 26)

    def test_freshly_generated_tails(self):
        for backend in ("auto", "python"):
            for t in (0, 2, 7):
                a = place(t)
                self.assertGreaterEqual(a, 32*t+22)
                self.assertEqual((38+a+39*t) % 143, 92)
                for z in (0b101011011111, 0b101011011110):
                    x = prepare(z, t)
                    y = z
                    for _ in range(t):
                        y = step(y)
                    _, (bits,) = sample(x, [(t, a-9, 17)], backend)
                    self.assertEqual(bits, KEY+f"{y & 255:08b}"[::-1])
                    through = t+2*a-3
                    _, hit = first(x, "00", through, backend, site=2, vertical=True)
                    self.assertEqual(hit, through if y & 1 else None)

    def test_live_and_empty(self):
        for raw in ("0", "1"):
            z = run(raw, 0)
            self.assertEqual((z.tick, z.site, z.trace), (1025, 33009, raw))
            self.assertIsNone(z.alarm)
            self.assertEqual(z.flipped, 67040)
        z = run("0", 1)
        self.assertEqual((z.tick, z.site, z.trace), (4097, 131419, "0-"))
        self.assertEqual(z.alarm, 266932)
        self.assertIsNone(z.flipped)

    def test_delayed_report(self):
        self.assertEqual(run("", 0).alarm, 17210)
        self.assertEqual(run("", 0, 1).alarm, 50430)

    def test_validation(self):
        for raw, n, k in [("2", 0, 0), ("123", 0, 0), ("", 3, 0), ("", 0, -1),
                          ("1", 1, 0)]:
            with self.assertRaises(ValueError):
                visit(raw, n, k, table("3"))


if __name__ == "__main__":
    unittest.main()
