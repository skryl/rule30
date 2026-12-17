import unittest

from research.general.orbits.orbits import EXE
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.quadrant.queue_dial_quadrant import grow, plan, replay
from research.general.rule30.rule30 import Program


class Quadrant(unittest.TestCase):
    def test_dyadic_permutation(self):
        for j in range(10):
            m = 1 << j
            self.assertEqual({grow(i) % m for i in range(m)}, set(range(m)))
            self.assertTrue(all(grow(i) % 143 == 0 for i in range(m)))

    def test_fixed_delays(self):
        row = initial(Program(("1",)), "1")
        for n in range(4):
            s = plan(row, n)
            self.assertTrue(200 <= s.first < 343)
            for m in range(1 << (3*n)):
                self.assertEqual((s.ray+40*(1+s.delay(m))) % 143, 54)

    @unittest.skipUnless(EXE.is_file(), "large native light cones")
    def test_native(self):
        for w in ("0", "1"):
            self.assertEqual(replay(Program(("",)), w, 0)[1], int(w))
        _, head, _, _, times, _ = replay(Program(("1",)), "1", 1)
        self.assertEqual((head, len(times), times[-1]), (1, 8, 403999233))
