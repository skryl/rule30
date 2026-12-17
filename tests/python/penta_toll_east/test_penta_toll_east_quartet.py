"""Four-way admission, single-orbit composition, and diagnostic controls."""
import unittest

from research.penta_toll_east.quartet.penta_toll_east_quartet import EAST, decoder, replay, seed


class QuartetTest(unittest.TestCase):
    def test_all_prefixes(self):
        self.assertEqual([decoder(f"{i:03b}") for i in range(8)], [3, 0, 1, 1, 2, 2, 2, 2])
        with self.assertRaises(ValueError):
            decoder("0010")

    def test_only_two_sites(self):
        base = seed(0)
        for payload in range(4):
            row = seed(payload)
            changed = [row.start+j for j, (a, b) in enumerate(zip(base.data, row.data)) if a != b]
            expected = [k for j, k in enumerate((8, 25)) if payload >> j & 1]
            self.assertEqual((row.start, len(row.data)), (base.start, len(base.data)))
            self.assertEqual(changed, expected)
            result = replay(payload)
            self.assertEqual(result.states, (0, payload))
            self.assertEqual(result.sensors, (("001", "010", "111", "000")[payload],))
            self.assertEqual(result.outputs, (f"{payload:02b}"[::-1],))

    def test_ordinary_subsequent_admissions(self):
        result = replay(1, turns=3)
        self.assertEqual(result.states, (0, 1, 1, 2))
        for initial in range(5):
            r = replay(0, state=initial, patch="0"*len(EAST))
            self.assertEqual(r.states[1], decoder(r.sensors[0]))

    def test_individual_raw_sites_are_causal(self):
        for x, answer in ((168, 2), (169, 1), (170, 0)):
            with self.subTest(x=x):
                self.assertEqual(replay(3, flip=(69108, x)).states, (0, answer))


if __name__ == "__main__":
    unittest.main()
