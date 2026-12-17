import unittest
from itertools import islice, product

from research.compass_queue.overview.compass_queue import launch
from research.coupler.study_return.coupler_return import date, encode, receive, route, seed, trace, window


def programs(q):
    for x in ("0", "1"):
        yield x+"1"+"".join(x if i % 2 == 0 else "0" for i in range(2, q+2))


class ReturnTests(unittest.TestCase):
    def test_rewrite(self):
        for q, h, b in product(range(5), range(4), range(2)):
            for p in programs(q):
                t = trace(p, seed(q, h, b))
                i = date(q, h)
                _, v = next(islice(t, i, None))
                self.assertEqual(v, encode("0"+str(b)+"0"*(2*q)))
                j, x = next(islice(t, 8, None))
                self.assertEqual(j, i+9)
                self.assertEqual(x[0], str(b))
                self.assertEqual(next(t)[1], x[1:]+(route(p) if b else ""))
                if not b:
                    self.assertIn("", (v for _, v in islice(t, 1000)))

    def test_repeats(self):
        for q in range(8):
            for p in programs(q):
                r = p+"0"*q
                cycle = 20*len(r)+8*(len(p)-1)*r.count("1")
                first = date(q, 2)+20*len(r)+8*(len(p)-1)
                t = trace(p, seed(q, 2, 1))
                for i in range(5):
                    j, x = next(islice(t, first if i == 0 else cycle-1, None))
                    self.assertEqual((j, j % 8, x), (first+i*cycle, 4, encode(r)))

    def test_clock(self):
        for q, h, b in product(range(6), range(5), range(2)):
            for p in programs(q):
                w = seed(q, h, b)
                d, level = receive(p, q, h, w)
                period, unit, floor = window(p, q, h)
                self.assertEqual(b, level)
                tick = 33*d+2
                self.assertEqual(tick % period, 0)
                self.assertLess(tick-33*unit*period, (floor-1)*unit*period)
                self.assertGreaterEqual(tick, (floor-1)*unit*period)
                k, x = next(islice(trace(p, w), date(q, h)+9, None))
                raw = period*(launch(3*k, x)-launch(0, encode(w))+(3 << (3*k)))
                self.assertGreater(tick, raw)
                self.assertEqual((tick-raw) % (2*unit*period), 0)
