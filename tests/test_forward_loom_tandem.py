import unittest
from itertools import product

from research.forward_loom.tandem.forward_loom_tandem import Report, controls, replay


class TandemTests(unittest.TestCase):
    def test_contacts(self):
        self.assertEqual(replay(), (
            Report("", "", 0, 29, 660),
            Report("", "0001", 1, None, None),
            Report("0001", "", 1, None, None),
            Report("0001", "11", 0, 29, 526),
        ))

    def test_delay(self):
        for d, n in ((0, 5), (2, 3), (7, 6)):
            r = replay("00"*d+"1"*n)
            self.assertEqual([v.gap for v in r], [660+40*d, None, None, 526])
            self.assertEqual([v.later_writes for v in r], [0, n+1, n+1, 0])

    def test_continuations(self):
        for word in product("01", repeat=3):
            self.assertEqual(replay("".join(word))[-1].gap, 526)

    def test_independent_inputs(self):
        ref = controls(0, 0, "")
        for b, c in product((0, 1), repeat=2):
            x = controls(b, c, "")
            diff = [i for i, (a, v) in enumerate(zip(ref, x)) if a != v]
            self.assertEqual(diff, [104, 124]*b+[184, 204]*c)
            self.assertEqual(x[268:640], controls(1, 1, "110")[268:640])


if __name__ == "__main__":
    unittest.main()
