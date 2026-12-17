import itertools
import unittest

from research.double_relay_bobbin_track.seven_wheel_flex.double_relay_bobbin_track_seven_wheel_flex import (
    confirm, example, packets, protects, starts,
)


def matched(phases):
    return (4, 0) in zip(phases, phases[1:])


class FlexTests(unittest.TestCase):
    def test_every_retained_subset(self):
        for length in range(6):
            for phases in itertools.product((0, 4, 2, 5), repeat=length):
                self.assertTrue(protects(phases, starts(phases)))
                for mask in itertools.product((False, True), repeat=length):
                    if protects(phases, mask):
                        actual = list(itertools.compress(phases, mask))
                        self.assertEqual(matched(actual), matched(phases))

    def test_roles(self):
        self.assertTrue(protects([4, 4, 2, 3, 1, 0], [0, 1, 0, 0, 1, 1]))
        self.assertFalse(protects([4, 2, 0], [1, 0, 1]))
        self.assertFalse(matched([4, 2, 0]))
        self.assertTrue(matched([4, 0]))
        with self.assertRaises(ValueError):
            protects([4], [])

    def test_two_branches(self):
        self.assertEqual(example("0"*11), [(870, 47), (73, 47), (59, 47)])
        self.assertEqual(example("0"*10+"1"), [(884, None), (75, None), (50, None)])

    def test_extreme_copy_counts(self):
        for rounds in (0, 1, 10, 10**20):
            pulses = list(packets("001", "0"*11, 1250,
                                  lambda i: 201 if i % 5 == 1 else 1, rounds=rounds))
            self.assertEqual(confirm(pulses), 47)
            self.assertEqual(confirm(p for p in pulses if p.copy == 0), 47)
            self.assertTrue(all(u.latest < v.earliest for u, v in zip(pulses, pulses[1:])))
        with self.assertRaises(ValueError):
            list(packets("001", "0", 1, lambda i: 1, rounds=-1))


if __name__ == "__main__":
    unittest.main()
