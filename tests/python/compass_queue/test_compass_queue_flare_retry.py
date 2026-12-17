import unittest

from research.compass_queue.flare_retry import compass_queue_flare_retry as retry
from research.general.orbits.orbits import sample


class Retry(unittest.TestCase):
    def test_input_bits(self):
        for word in ("00", "01", "10", "11"):
            a, b = map(int, word)
            x = retry.encode(3, word)
            self.assertEqual((x.start, len(x.data)), (48, 37))
            z = retry.fuel(word)
            self.assertEqual(retry.tap(z, 1), 32)
            self.assertEqual(retry.tap(z, 4), 24 if a else 21)
            self.assertEqual(x[x.start+retry.tap(z, 1)], a)
            self.assertEqual(x[x.start+retry.tap(z, 4)], b)
        for x, y, pos in (("11", "01", 32), ("01", "00", 21), ("10", "11", 24)):
            self.assertEqual(retry.fuel(x) ^ retry.fuel(y), 1 << pos)

    def test_commands(self):
        self.assertEqual(retry.launches("00"), ((0, "00"), (6, "0"), (54, "")))
        self.assertEqual(retry.launches("01"), ((0, "01"), (6, "1"), (790, "1"), (918, "")))
        self.assertEqual(retry.launches("10"), ((0, "10"), (2, "0"), (50, "")))
        self.assertEqual(retry.launches("11"), ((0, "11"), (2, "1"), (786, "1"), (914, "")))

    def test_contact(self):
        for word, j in (("10", 15), ("11", 16), ("01", 402)):
            row = retry.encode(0, word)
            _, cells = sample(row, [(11*k, row.start, 4) for k in range(j+2)], "python")
            self.assertEqual(cells[:j+1], ["0001"]*(j+1))
            self.assertEqual(cells[-1], "0000")

    def test_alarm(self):
        for n in (0, 7, 51):
            self.assertIsNone(retry.replay(n, "00").first)
            for word, t in (("01", 4451), ("10", 194), ("11", 205)):
                self.assertEqual(retry.replay(n, word).first, t+26*n)

    def test_interventions(self):
        for word, name, t in (("11", "first", 4451), ("01", "middle", 392),
                              ("01", "generated", 4528)):
            self.assertEqual(retry.replay(2, word, edit=name, backend="python").first, t+52)

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            retry.encode(-1, "01")
        with self.assertRaises(ValueError):
            retry.replay(0, "00", edit="generated")
        with self.assertRaises(ValueError):
            retry.fuel("010")
