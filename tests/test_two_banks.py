from itertools import product
import unittest

from research.two.banks.two_banks import COMPACT, DIRECT, State, check, run


class TwoBanks(unittest.TestCase):
    def test_feedback(self):
        for code in COMPACT, DIRECT:
            check(code)
            for bits in product((0, 1), repeat=6):
                old = s = State(*bits)
                for _ in range(8):
                    u = s.cycle(code)
                    self.assertEqual(u.target(), (u.x0, u.x1)[s.clock])
                    self.assertEqual((s.y0 ^ u.y0, s.y1 ^ u.y1), (1-s.target(), s.target()))
                    s = u
                self.assertEqual(old, s)

    def test_ordinary(self):
        for code in COMPACT, DIRECT:
            rows = list(run(State(0, 0, 0, 0, 0, 0), 4, code))
            self.assertEqual([(x, y) for _, _, x, y, *_ in rows],
                             [(0, 0), (1, 1), (0, 1), (1, 0)])
            if code == DIRECT:
                for _, _, _, y, state, output in rows:
                    self.assertEqual(state.r ^ output, (state.y0, state.y1)[y])
