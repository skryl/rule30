"""Site-five diagnostic and sharp counterexamples on literal Rule 30 rows."""
import unittest

from research.general.lamp_fifth import lamp_fifth as f


class TestLampFifth(unittest.TestCase):
    def test_empty(self):
        ticks = f.hits(3, 160, "python")
        self.assertEqual(ticks, [23, 63, 79, 119])
        pulses = [f.replay(3, t, "python") for t in ticks]
        self.assertEqual([p.written for p in pulses], [5, 44, 61, 100])
        self.assertEqual(pulses[2].intervening, ("00", "11"))

    def test_all_alarms(self):
        for word in (0, 3, 7, 19, 1139, (1 << 72) + 235):
            ticks = f.hits(word, 1408, "python")
            self.assertTrue(ticks)
            for t in ticks:
                p = f.replay(word, t, "python")
                self.assertNotEqual(p.old, p.new)
                self.assertEqual((p.real_start, p.alternate_start), (t+10, t+2))

    def test_dates(self):
        for x, d in ((312, 1), (4375, 3), (235, 4), (291, 5), (135, 7)):
            self.assertEqual(f.replay(x, 23, "python").written, d)
            self.assertEqual(f.replacements(x), {d})

    def test_four_taps(self):
        seen = set()
        for x, y in ((2531, 2555), (603, 631), (2439, 2539), (2535, 2539)):
            self.assertFalse(f.replacements(x) & f.replacements(y))
            mask = f.advance(x, 0, 2) ^ f.advance(y, 0, 2)
            sites = {k+1 for k in range(mask.bit_length()) if mask >> k & 1}
            self.assertTrue(sites)
            self.assertFalse(sites & seen)
            seen.update(sites)

    def test_unique(self):
        for i, x in enumerate((303, 227, 303, 235, None, 907, 487, 291) + (3,)*25, 1):
            if x is not None:
                self.assertEqual(f.advance(f.advance(x)) & 31, 19)
                self.assertFalse(f.replacements(x, i))

    def test_no_fourth(self):
        words = (231, 943, 995, 251, 299, 1027, 231, 231, 231, 255, 231, 255,
                 151, 151, 151, 151, 151, 119) + (79,)*15
        for i, x in enumerate(words, 1):
            real = f.observe(x, 0, 32, "python")
            self.assertEqual([j for j, row in enumerate(real) if f.alarm(row)], [31])
            self.assertFalse(f.replacements(x, i, extra=True))
            for t in range(1, 8):
                copy = f.observe(x, 0, 32, "python", (t, i))
                # The base sampler applies changes after sampling the edited row.
                if i <= 13:
                    k = 6+i
                    copy[t] = copy[t][:k]+str(1-int(copy[t][k]))+copy[t][k+1:]
                self.assertFalse(f.gate(copy[7]) == "001" and copy[8][7:9] == "11" and
                                 not any(map(f.alarm, copy[8:])))

    def test_domain(self):
        for t in (7, 15, 24):
            with self.assertRaises(ValueError):
                f.replay(3, t, "python")
        with self.assertRaises(ValueError):
            f.hits(3, -1)


if __name__ == "__main__":
    unittest.main()
