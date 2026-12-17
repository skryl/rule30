from itertools import product
import unittest

from research.flare.tidepool.flare_tidepool import certificates, install, late, place, prefix, queue, run, tape, trace
from research.general.orbits.orbits import sample


class Tidepool(unittest.TestCase):
    def test_masks_and_boundary(self):
        self.assertEqual(certificates(), 144)
        for n in range(128):
            out = trace(f"{n:07b}", 155)
            for t, v in enumerate(out):
                if t % 11 not in (2, 4, 6, 8):
                    self.assertEqual(v, str(int(t % 11 == 10)))

    def test_four_windows(self):
        for t in (2, 4, 6, 8, 13, 15, 17, 19):
            west = prefix(t)
            for bits in ("", "0", "1", "1101"):
                a = run(west, bits, t)
                self.assertEqual(a.contact, int(trace(bits, t)[-1]))
                self.assertEqual(a.first_pair is None, not a.contact)
        self.assertEqual(run(prefix(4), "01100", 4, "python").backend, "python")

    def test_literal_queue(self):
        west = prefix(41)
        for letters in product("01", repeat=3):
            for tail in ("", "10", "110100000101"):
                s = "".join(letters)
                x = queue(west, s, tail)
                self.assertEqual(x.first_pair, 3240 if s == "000" else None)
                self.assertEqual(x.flipped, None if s == "000" else 3240)
                row = install(west, tape(s, tail))
                self.assertEqual(row.start+len(west.data), 1603)
                self.assertEqual(row.data[:len(west.data)], west.data)
                self.assertEqual("".join(str(row[i]) for i in (1603, 1608, 1613)), s)

    def test_all_early_ticks(self):
        west = prefix(41)
        t = 41+2*place(41)-3
        windows = [(u, 2, 1) for u in range(t+1)]
        _, on = sample(install(west, tape("000", "11")), windows)
        _, off = sample(install(west, tape("101", "")), windows)
        self.assertEqual(on[:-1], off[:-1])
        self.assertEqual((on[-1], off[-1]), ("0", "1"))

    def test_delayed_bit(self):
        x, y = late(45, 156)
        self.assertEqual((x.contact, y.contact), (1, 0))

    def test_validation(self):
        for t in (-9, 0, 1, 3, 5, 7, 9, 10):
            with self.assertRaises(ValueError):
                prefix(t)
        with self.assertRaises(ValueError):
            tape("1", "1")
        with self.assertRaises(ValueError):
            run(prefix(4), "01", 15)
        with self.assertRaises(ValueError):
            trace("11x", 3)


if __name__ == "__main__":
    unittest.main()
