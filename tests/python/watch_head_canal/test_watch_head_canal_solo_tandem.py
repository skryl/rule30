from itertools import product
import unittest

from research.watch_head_canal.solo_tandem import watch_head_canal_solo_tandem as tandem


class TandemTests(unittest.TestCase):
    def test_widths(self):
        for h in range(5):
            for b in (0, 1):
                w = ["0"]*(5 << h)
                w[2 << h] = str(b)
                k = 40*len(w)-20
                self.assertEqual(tandem.classes("".join(w)), (k, 3*k+61, b))

    def test_search(self):
        for r in range(1, 10):
            seed = 3 << (2 << r)
            i = (tandem.walk(seed, 1 << r) ^ seed).bit_length()-1
            origin = seed >> i
            dates = [tandem.seek(lambda t: tandem.walk(origin, t), r, c) for c in (0, 1)]
            self.assertLess(dates[0], dates[1])
            for b, c in product((0, 1), repeat=2):
                self.assertEqual(tandem.walk(origin, dates[c]+((1-b) << r)) & 3, b+2*c)

    def test_rejection(self):
        with self.assertRaises(ValueError):
            tandem.seek(lambda _: 0, 3, 1)
        with self.assertRaises(ValueError):
            tandem.fixture(0, 2)

    @unittest.skipUnless(tandem.EXE.is_file(), "make orbit_fast")
    def test_rail(self):
        for b, c in product((0, 1), repeat=2):
            raw = tandem.fixture(b, c)
            scalar = tandem.fixture(b, c, backend="scalar")
            self.assertEqual(raw[1:], scalar[1:])
            self.assertEqual(raw.chosen, (16, 63)[c])
            self.assertEqual(raw.alarm, None if b else (4370, 15479)[c])
            self.assertEqual(raw.decoy, ((128, 175)[c], str(1-b)+str(c)))

    @unittest.skipUnless(tandem.EXE.is_file(), "make orbit_fast")
    def test_all_routes(self):
        for b, c in product((0, 1), repeat=2):
            for j in range(137, 156):
                a = tandem.local(b, c, j, suffix="011"*313)[1]
                self.assertEqual(a is None, bool(b))
                if j == 137:
                    self.assertEqual(a, None if b else (645, 659)[c])


if __name__ == "__main__":
    unittest.main()
