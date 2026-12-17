import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.two.five_arrival.two_five_arrival import Opening, control, patch, record, replay, replay_record, size
from research.two.five_rearm.two_five_rearm import Command


FAST = INVERSE_EXE.is_file() and EXE.is_file()


class ArrivalTest(unittest.TestCase):
    def test_fixed_tap(self):
        self.assertEqual([size(i) for i in range(4)], [0, 568, 1144, 1720])
        for b in range(4):
            for up in range(2):
                cmd = control(b, up, backend="python")
                self.assertEqual(len(cmd), 7567)
                x = record(0, b, up, backend="python")
                self.assertEqual(x.data[:7567], cmd)
                self.assertEqual(replay_record(0, b, up, backend="python"),
                                 (Opening(6591, -960, b, 1, (b+2*up-1) % 4),))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_variable_count(self):
        for n in range(4):
            self.assertEqual(record(n, 3, 1).data[:7567], control(3, 1))
            run = replay_record(n, 3, 1)
            self.assertEqual([(r.before, r.hit, r.after) for r in run],
                             [(3, 0, 3)]*n+[(3, 1, 0)])
            self.assertEqual([r.tick-r.site for r in run], [7551]*(n+1))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_live_borrow(self):
        ds = [Command(0, 3, 0)]
        x, y = (patch(1, 1, 0, q, ds) for q in (0, 1))
        self.assertEqual(x.data[:-2], y.data[:-2])
        self.assertEqual((x[0], y[0], x[1], y[1]), (0, 1, 1, 1))
        slow = replay(1, 1, 0, 0, ds)
        fast = replay(1, 1, 0, 1, ds)
        self.assertEqual(slow, (1, 568, (Opening(478426, -68656, 1, 0, 1),
                                         Opening(607706, 60624, 1, 1, 0))))
        self.assertEqual(fast, (0, 0, (Opening(478426, -68656, 1, 1, 0),)))
        self.assertEqual(replay(1, 1, 0, 0, ds, flip=True), (1, *fast[1:]))


if __name__ == "__main__":
    unittest.main()
