import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD
from research.penta_toll_swift.ring.penta_toll_swift_ring import WARMUP, replay, western, word


class RingInputTests(unittest.TestCase):
    def test_word(self):
        def changes(a, b):
            return [208+i for i, (x, y) in enumerate(zip(word(0, 0), word(a, b))) if x != y]
        self.assertEqual(word(0, 0), "1111111111000")
        self.assertEqual(word(1, 1), "0110011010001")
        self.assertEqual(changes(1, 0), [220])
        self.assertEqual(changes(0, 1), [208, 211, 212, 215, 217])

    def test_invalid(self):
        for args in ((1, 2), (-1, 1)):
            with self.assertRaises(ValueError):
                word(*args)
        with self.assertRaises(ValueError):
            western(0, "auto")


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class RingRawTests(unittest.TestCase):
    def test_full_cycle_and_four_returns(self):
        # The last return reads B again. The pair for input 10 crosses
        # the eight-turn boundary. Also check a nonzero repeating east tail.
        turns = {(0, 0): (4, 6), (0, 1): (1, 2, 9, 10),
                 (1, 0): (0, 7, 8), (1, 1): (3, 5, 11)}
        for (a, b), times in turns.items():
            with self.subTest(a=a, b=b):
                trial = replay(a, b, turns=12, east="011", full=(a, b) == (1, 0))
                self.assertEqual(trial.received, f"{a}{b}{a}{a}{a}{b}")
                self.assertEqual(trial.taps, (str(a)*3+"00"+str(b)+"0"*6+
                                              str(a)*3+"00"+str(b)))
                self.assertEqual(trial.received[2:], trial.taps[:3]+trial.taps[5])
                self.assertEqual(trial.alarms, tuple(WARMUP+ANCHOR+PERIOD*t for t in times))
                self.assertEqual(bool(trial.reports), a != b)
                self.assertEqual(sum(t < WARMUP+8*PERIOD for t in trial.alarms), 2)


if __name__ == "__main__":
    unittest.main()
