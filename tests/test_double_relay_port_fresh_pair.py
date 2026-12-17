"""All four choices from the same raw pair, with independent edit coordinates."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.port_fresh_pair.double_relay_port_fresh_pair import LABELS, changes, pins, pulses, replay, rotate, trial
from research.general.orbits.orbits import EXE


class Local(unittest.TestCase):
    def test_all_choices(self):
        for pair in LABELS[1:]:
            for target in LABELS[1:]:
                want = tuple((t, -301) for i, t in enumerate((13791, 33489))
                             if target[i] != pair[i])
                goals = [(target,)*4, (rotate(target),)*4]
                self.assertEqual(changes("011", pair, goals), want)

    def test_invalid(self):
        for targets in ([], [("01",)], [("10", "2")]):
            with self.assertRaises(ValueError):
                changes("1", "11", targets)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_one_common_seed(self):
        for target, hits in (("11", (112740, 125872)), ("01", (106174, 119306)),
                             ("10", (99608,)), ("00", (93042,))):
            obs = trial("1", "0", "11", target)
            self.assertEqual(pulses(obs), hits)
            self.assertEqual(obs.entered[:3], (26, 26, 238))
            self.assertEqual(pins(obs.written[6]), tuple(map(int, target)))
            self.assertEqual(pins(obs.written[11]), tuple(map(int, target)))

    def test_repeated_writes(self):
        goals = [("11", "00", "11")]
        self.assertEqual(changes("10", "00", goals),
                         tuple((6566*i+659, -301) for i in (2, 5, 9, 10, 13, 14)))
        obs = replay("10", "01", "00", goals)
        self.assertEqual([pins(obs.written[i]) for i in (6, 10, 14)], [(1, 1), (0, 0), (1, 1)])

    def test_later_round(self):
        goals = [("11",), ("01",)]
        self.assertEqual(changes("", "11", goals),
                         tuple((6566*i+659, -301) for i in (18, 21)))
        obs = replay("", "", "11", goals)
        self.assertEqual([pins(obs.written[i]) for i in (6, 22)], [(1, 1), (0, 1)])


if __name__ == "__main__":
    unittest.main()
