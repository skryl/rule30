import unittest

from research.compass_bell_seven_sound.balance import compass_bell_aperture_seven_sound_balance as balance


class BalanceTests(unittest.TestCase):
    def test_all_binary_words(self):
        for d, n, count in [(0, 0, 16), (0, 7, 184), (1, 4, 416), (2, 2, 944)]:
            rows = balance.family(d, n)
            self.assertEqual(len(rows), 1 << n)
            self.assertEqual({a.count for a, _ in rows}, {count})
            self.assertEqual(len({a.ray for a, _ in rows}), 1)
            self.assertEqual(len({a.first for a, _ in rows}), 1 << n)
            self.assertEqual(sum(b for _, b in rows), (1 << n)//2)

    def test_toggle_every_bit(self):
        for d in range(2):
            word = "1011010"
            old, value = balance.check(d, word)
            for i, bit in enumerate(word):
                changed = word[:i]+str(int(bit)^1)+word[i+1:]
                new, b = balance.check(d, changed)
                self.assertEqual(old.ray, new.ray)
                self.assertNotEqual(old.time, new.time)
                self.assertNotEqual(value, b)

    def test_scan(self):
        self.assertEqual(balance.PERIOD, 14190592)
        self.assertEqual(balance.raw(0, ""), "010101000100")
        self.assertEqual(balance.prepare(balance.raw(2, "10")).count, 944)

    def test_validation(self):
        for d, n in [(0, -1), (-1, 0)]:
            with self.assertRaises(ValueError):
                balance.family(d, n)
        with self.assertRaises(ValueError):
            balance.raw(1, "2")


if __name__ == "__main__":
    unittest.main()
