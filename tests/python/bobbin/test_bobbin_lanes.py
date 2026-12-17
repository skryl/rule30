"""Independent checks on the stationary controller and its initial sites."""

from itertools import product
import unittest

from research.bobbin.lanes.bobbin_lanes import (
    EXE, INVERSE_EXE, date, first_difference, initial_sites, pole, replay, states,
)


class Classification(unittest.TestCase):
    def test_all_short_prefixes(self):
        for length in range(1, 9):
            for xs in product("NC", repeat=length):
                p = "".join(xs)
                for start in range(8):
                    path = states(p+"N"*6, start)
                    actual = path.index(4) if 4 in path else None
                    self.assertEqual(date(p, start), actual)
                    if actual is None:
                        self.assertEqual(path[1:-3], path[4:])

    def test_positive_has_single_witness(self):
        for length in range(1, 7):
            for xs in product("NC", repeat=length):
                p = "".join(xs)
                for i in range(8):
                    first = date(p, i)
                    if first is None:
                        continue
                    killed = []
                    for j, op in enumerate(p):
                        alt = p[:j]+("N" if op == "C" else "C")+p[j+1:]
                        t = date(alt, i)
                        if t is None or first < t:
                            killed.append(j)
                    self.assertLessEqual(len(killed), 1)

    def test_sharp_profiles(self):
        self.assertEqual([date("CCCC", i) for i in range(8)], [2, 3, 1, 4, 0, 5, 4, 3])
        for s in range(1, 40):
            if s % 3:
                self.assertEqual(date(("C"+"N"*(s-1))*4, 5), 3*s+2)

    def test_reject_incomplete_inputs(self):
        for p in ("", "C0", "x"):
            with self.assertRaises(ValueError):
                date(p)
        with self.assertRaises(ValueError):
            first_difference("NN", "NNC")
        with self.assertRaises(ValueError):
            pole(-1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_sites_are_triangular(self):
        observed = [initial_sites(p) for p in ("NN", "NC", "CN", "CC")]
        self.assertEqual(observed, ["00", "01", "11", "10"])
        self.assertEqual(first_difference("NN", "NC"), -131324)
        self.assertEqual(first_difference("CN", "NN"), -61787)

    def test_sharp_timing(self):
        trial = replay("NNNCNN")
        self.assertEqual(trial.six[:4], ("001000", "110000", "001101", "001000"))
        self.assertEqual(trial.instructions, "NNNCNN")
        self.assertEqual(trial.alarms, (348650,))
        j = first_difference("NNNCNN", "NNNN")
        self.assertEqual(j, -270398)
        self.assertEqual(trial.alarms[0]+j, 78252)

    def test_nontriggering_copy(self):
        a = replay("NCCN", 0)
        self.assertEqual(a.instructions, "NCCN")
        self.assertEqual(a.six, ("001000", "110000", "001101", "001000"))
        self.assertEqual(a.alarms, ())


if __name__ == "__main__":
    unittest.main()
