from itertools import product
import unittest

from research.compass_bell.seven_rotor.compass_bell_aperture_seven_rotor import DELAY, encode, replay, source
from research.general.orbits.orbits import sample


class RepeatedControl(unittest.TestCase):
    def test_one_arbitrary_visit(self):
        n = 16
        for gate in (2, 4):
            for a, b, c in product(range(2), repeat=3):
                s = encode(n, 1, gate, a, b, c)
                normal = replay(n, 1, gate, a, b, c)
                self.assertEqual(normal.first, 1226 if gate == 4 else None)
                for skip in range(n-10):
                    trial = replay(n, 1, gate, a, b, c, "1", skip=skip)
                    self.assertEqual(trial.first, 1226 if gate == 2 else None)
                    ((t, j, _),) = trial.visits
                    _, windows = sample(s, [(k, 0, 2) for k in range(trial.last_tick+1)],
                                        flip=(t, j))
                    seen = next((k for k, x in enumerate(windows) if x == "01"), None)
                    self.assertEqual(seen, trial.first)

    def test_lists_and_data(self):
        for g in range(8):
            for a, b, c in product(range(2), repeat=3):
                for choices in ("000", "100", "010", "001", "110", "101", "011", "111"):
                    out = replay(19, 2, g, a, b, c, choices, skip=2)
                    self.assertEqual(len(out.visits), 3)
                    if choices == "111":
                        self.assertEqual(out.first, DELAY[a+2*b+4*c]+1078)
                    for (t, j, bit), (d, y, _) in zip(out.visits, out.visits[1:]):
                        self.assertEqual(j-y, 30)
                        self.assertEqual(d-t, 56 if bit else 140)

    def test_count_inequality(self):
        for k in (0, 2, 5):
            for n in range(6):
                out = replay(30, k, 4, 0, 1, 1, "1"*n+"0"*(5-n))
                self.assertEqual(out.first is not None, n != k)
                out = replay(30, k, 2, 0, 1, 1, "1"*n+"0"*(5-n))
                self.assertEqual(out.first is not None, n >= k)

    def test_inputs(self):
        s = encode(14, 2, 1, 0, 0, 1)
        _, data = source(14, 2, 1, 0, 0, 1)
        left = 1-s.start
        self.assertEqual(len(data), left+15*16+16)
        self.assertEqual([x & 1 for x in data], [s[i-left] for i in range(len(data))])
        self.assertEqual([i-left for i, x in enumerate(data) if x >= 2], [-left, 0, 1])


if __name__ == "__main__":
    unittest.main()
