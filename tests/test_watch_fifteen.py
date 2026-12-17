import unittest

from research.watch.fifteen import watch_fifteen as machine


class FifteenTests(unittest.TestCase):
    def test_count_and_wall(self):
        for d in range(18):
            x = machine.pack(d, 1)
            self.assertEqual(machine.count(x), d)
            self.assertEqual(x >> (15*d), 1)
        self.assertEqual(machine.WALL, "000110011111111")
        self.assertEqual(machine.report_time(0, 1, 13), 819)
        self.assertEqual(machine.report_time(1, 1, 13), 476)

    def test_automatic(self):
        for a in (0, 1):
            for b in (0, 1):
                for d in (4, 5, 6, 13, 17, 49):
                    extra = (1 << 71) + 19*d
                    trace = machine.replay(a, b, d, extra=extra, autonomous=True)
                    self.assertEqual(trace.first, machine.report_time(a, b, d))
                    self.assertEqual(trace.control_bit, a & b)
                    self.assertEqual(len(trace.visits), d-3)
                    self.assertEqual(trace.visits[-1][1], 0)

    def test_variable_period(self):
        trace = machine.replay(1, 0, 35, autonomous=True)
        self.assertEqual([visit[0] for visit in trace.visits if visit[-1] == 81],
                         [738, 1431, 2124])
        self.assertEqual({visit[-1] for visit in trace.visits}, {45, 63, 81})
        self.assertEqual(trace.first, 2205)
        for v, w in zip(trace.visits, trace.visits[1:]):
            self.assertEqual((w[0], w[1], w[2]), (v[0]+v[-1], v[1]-1, v[-2]))

    def test_final_control(self):
        for n in (0, 1, 2, 8):
            trace = machine.replay(1, 0, 13+11*n, extra=482, autonomous=True, last=True)
            self.assertEqual(trace.first, 808+693*n)
            self.assertEqual(trace.visits[-2], (738+693*n, 1, 0, 0, 0, 0, 63))

    def test_receiver(self):
        for d in (7, 10, 26):
            for a in (0, 1):
                for b in (0, 1):
                    for change in (False, True):
                        r = machine.replay(a, b, d, extra=0xCE713, change=change)
                        bit = (a & b) ^ change
                        if bit:
                            self.assertEqual(r.count_at_receiver, 0)
                            self.assertEqual(r.first, 36*d + 31)
                        else:
                            self.assertGreaterEqual(r.count_at_receiver, (3*d-2)//7)
                            self.assertIsNone(r.first)
                            self.assertEqual(r.stable, 36*d + 90)
                        self.assertEqual(r.accumulator, ((36*d+30, bit),))

    def test_nand(self):
        r = machine.replay(0, 1, 10, "1?")
        self.assertEqual((r.count_at_receiver, r.accumulator, r.first),
                         (4, ((390, 0), (490, 1)), 491))
        s = machine.replay(1, 1, 10, "1?")
        self.assertEqual((s.count_at_receiver, s.accumulator, s.first),
                         (0, ((390, 1), (490, 0), (590, 0)), None))
        t = machine.replay(0, 1, 10, "1?", change=True)
        self.assertEqual((t.count_at_receiver, t.accumulator, t.first),
                         (s.count_at_receiver, s.accumulator, s.first))

    def test_range(self):
        for args, kwargs in [
            ((2, 0, 10), {}),
            ((1, 0, 6), {}),
            ((1, 1, 3), dict(autonomous=True)),
            ((0, 0, 13), dict(last=True)),
            ((1, 1, 13), dict(autonomous=True, last=True)),
            ((0, 0, 13), dict(autonomous=True, change=True)),
        ]:
            with self.assertRaises(ValueError):
                machine.replay(*args, **kwargs)


if __name__ == "__main__":
    unittest.main()
