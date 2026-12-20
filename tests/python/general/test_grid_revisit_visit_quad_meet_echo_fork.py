import unittest

from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo_fork as fork
from research.general.orbits.orbits import EXE


class EchoForkTest(unittest.TestCase):
    def test_live_arithmetic(self):
        for u in (0, 1):
            for v in (0, 1):
                fire = int(u or not v)
                for h, write, add in ((0, 2, 3), (2, 2, 3), (5, 0, 0)):
                    op = fork.Op(u, v, write, add)
                    sample = fork.replay(h, op)
                    count = write if fire else 2*h+add
                    self.assertEqual(sample[1:], (u, v, fire, 0 if fire else 2*h,
                                                  1-fire, count, str(int(count > 0))*3))
                    if EXE.is_file():
                        self.assertNotEqual(sample.engine, "python")

    def test_independent_controls(self):
        base = fork.install(2, fork.Op(0, 1, 1, 0))
        for u, v, site in ((1, 1, -42), (0, 0, -44)):
            other = fork.install(2, fork.Op(u, v, 1, 0))
            self.assertEqual((base.start, base.left, base.right, len(base.data)),
                             (other.start, other.left, other.right, len(other.data)))
            self.assertEqual([base.start+j for j, (x, y) in enumerate(zip(base.data, other.data))
                              if x != y], [site])

    def test_live_pin_and_reference(self):
        op = fork.Op(0, 1, 0, 0)
        normal = fork.replay(1, op, probes=1)
        self.assertEqual(normal[1:], (0, 1, 0, 2, 1, 2, "1"))
        forced = fork.replay(1, op, force_high=True, probes=1)
        self.assertEqual(forced[1:], (0, 1, 0, 0, 0, 0, "0"))
        for change, result in ((False, normal), (True, forced)):
            slow = fork.replay(1, op, probes=1, force_high=change, backend="python")
            self.assertEqual(slow.engine, "python")
            self.assertEqual(slow[1:], result[1:])
        self.assertEqual(fork.replay(2, fork.Op(0, 1, 2, 3), force_high=True).output, 2)

    def test_endless_input_and_fixed_alarm(self):
        for u in (0, 1):
            for v in (0, 1):
                op = fork.Op(u, v, 0, 0)
                x = fork.aligned(op)
                self.assertEqual((x[op.rays+753], x[op.rays+751]), (u, v))
                engine, start, through, alarms = fork.alarm(op)
                self.assertEqual(through, start+2887)
                if u or not v:
                    self.assertGreaterEqual(alarms[0], start)
                    self.assertTrue(any(start+1440 <= t <= start+2887 for t in alarms))
                else:
                    self.assertEqual(alarms, [])
                    self.assertTrue(fork.alarm(op, flip_gate=True)[3])
                if EXE.is_file():
                    self.assertNotEqual(engine, "python")

    def test_invalid(self):
        for bits in ((-1, 0, 0, 0), (0, 2, 0, 0), (1, 1, -1, 0), (1, 1, 0, -1)):
            with self.assertRaises(ValueError):
                fork.Op(*bits)
        with self.assertRaises(ValueError):
            fork.replay(0, fork.Op(0, 0, 0, 0), probes=-1)


if __name__ == "__main__":
    unittest.main()
