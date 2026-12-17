import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two.five_written.two_five_written import Cmd, Loop, SENSOR, program, replay


FAST = INVERSE_EXE.is_file() and EXE.is_file()


class WrittenTest(unittest.TestCase):
    def test_receiver(self):
        words = (34, 127, 114, 50, 42, 118, 126, 58)
        for k, word in enumerate(words):
            d, q = divmod(k, 2)
            for h in range(32):
                x = 4882+64*(d % 2)+8*(d//2)+((q+2+4*h) << 16)
                self.assertEqual(evolve(x, 8) & 127, word)
            for h in range(4):
                x = SENSOR+((word+128*h) << 11)
                self.assertEqual(evolve(x, 9) & 3, 2+((d-q) % 4 >= 2))
                if not word & 1:
                    self.assertEqual(evolve(x ^ (8 << 11), 9) & 3,
                                     2+((d-q) % 4 < 2))

    def test_lengths(self):
        for a, b, ca, cb, n in ((0, 0, 0, 0, 0), (0, 128, 256, 4, 3),
                                 (4**320, 4**200, 1, 0, 0)):
            d = Loop.tuned(a, b, ca, cb, n)
            self.assertEqual(d.period, d.a.ticks+d.b.ticks+14+d.pad)
            self.assertEqual(d.period, d.a.cells+d.b.cells+28+2*d.pad)
            self.assertGreater(d.a.debit.a, 0)
            self.assertGreater(d.b.debit.a, 0)
        for k, a, cut in ((0, 0, 0), (1, 5, 0), (1, 0, 5)):
            with self.assertRaises(ValueError):
                Cmd(0, k, a, cut)

    def check_write(self, cmd, write, changed=False):
        self.assertEqual(write.opened, cmd.a+cmd.bias)
        self.assertEqual(write.borrow, 0)
        self.assertEqual(write.trigger, 1-write.incoming)
        self.assertEqual(write.closed+write.trigger, write.opened)
        self.assertEqual(write.value, max(0, cmd.a-write.trigger))
        self.assertEqual(write.high, int(write.value > cmd.cut))
        self.assertEqual(write.sensor, write.high ^ int(changed))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_thresholds_and_tapes(self):
        for d in (Loop.tuned(0, 13), Loop.tuned(63, 9, 62, 8),
                  Loop(Cmd(0, 2, 0, 16), Cmd(0, 2, 16, 0))):
            self.assertTrue(program(d, 3).endswith(program(d, 2)))
            for q in range(2):
                for r in replay(d, q, 3, right="110010"):
                    self.check_write(d.a, r.a)
                    self.check_write(d.b, r.b)
                    self.assertEqual(r.a.incoming, q)
                    self.assertEqual(r.a.sensor, r.b.incoming)
                    self.assertEqual(r.outgoing, 1-r.b.sensor)
                    q = r.outgoing

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_long_borrow(self):
        d = Loop(Cmd(0, 67, 1), Cmd(0, 69, 1))
        self.assertEqual(d.pad, 0)
        x, y = replay(d, 0, 2)
        for c, first, second in ((d.a, x.a, y.a), (d.b, x.b, y.b)):
            self.assertEqual(first.closed, 2*4**c.k-1)
            self.assertEqual(second.closed, 2*4**c.k)
            self.check_write(c, first)
            self.check_write(c, second)
        self.assertEqual((x.outgoing, y.outgoing), (1, 0))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_written_digit_intervention(self):
        d = Loop.tuned(1, 1)
        self.assertEqual((d.period, d.pivot, d.origin+3), (13066, 5981, 548))
        x = replay(d, 0, 5)
        y = replay(d, 0, 5, edit=1)
        self.assertEqual([r.outgoing for r in x], [1, 0, 1, 0, 1])
        self.assertEqual([r.outgoing for r in y], [1, 1, 0, 1, 0])
        self.assertEqual(x[0], y[0])
        self.assertEqual(x[1].a.high, y[1].a.high)
        self.assertNotEqual(x[1].a.sensor, y[1].a.sensor)
        self.assertEqual(x[1].b.closed, y[1].b.closed+1)
        for i, r in enumerate(y):
            self.check_write(d.a, r.a, changed=i == 1)
            self.check_write(d.b, r.b)


if __name__ == "__main__":
    unittest.main()
