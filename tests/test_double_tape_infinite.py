import unittest
from itertools import product

from research.double_tape.infinite import double_tape_infinite as s
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve


class Infinite(unittest.TestCase):
    def test_period_and_sync(self):
        v = s.key()
        self.assertEqual(v & 65535, (v >> 4064) & 65535)
        self.assertEqual(evolve(v, 8) & ((1 << 4288)-1), v >> 16)
        for t, i in enumerate((36, 74, 124, 130, 165, 203, 227, 257), start=1):
            self.assertEqual((evolve(v, t) >> i) & 7, 2)
            self.assertTrue(32*t <= i and i+2 < 32*(t+1))

    def test_common_background(self):
        rows = [s.infinite(b, 1) for b in (0, 1, 5, 1234, 4**25)]
        for x in rows:
            self.assertEqual((x.left, x.right), (rows[0].left, "0"))
            self.assertEqual(len(x.left), 4064)
        off, on = s.infinite(9876, 0), s.infinite(9876, 1)
        self.assertEqual([i+on.start for i, (a, b) in enumerate(zip(off.data, on.data))
                          if a != b], [0])

    def test_no_observation_cutoff(self):
        for b, q in product((0, 1, 256, 9261), range(2)):
            x = s.infinite(b, q)
            for k in (8, 64, 512, 2048):
                r = s.replay(x, k)
                self.assertEqual((r.before, r.after), (b, (b-q) % (4**k)))
                self.assertEqual(r.signals[-1], int(b == 0 and q))

    def test_signal_after_finite_patch(self):
        x = s.infinite(0, 0)
        k = 1000
        self.assertLess(-16*k, x.start)
        signals = [(8*i, -8*i, 1) for i in (1, 625, 777, k)]
        self.assertEqual(sample(x, signals, "python")[1], ["0"]*4)
        altered = sample(x, signals, "python", flip=(8*625, -8*625))[1]
        self.assertEqual(altered, ["0", "0", "1", "1"])
        r = s.replay(x, k, force=(625, 1))
        self.assertEqual(r.after, 4**k-4**625)

    def test_long_operand(self):
        b = 4**59
        r = s.replay(s.infinite(b, 1), 128)
        self.assertEqual((r.before, r.after), (b, b-1))
        self.assertEqual(r.signals, (1,)*60+(0,)*69)


if __name__ == "__main__":
    unittest.main()
