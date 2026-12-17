import itertools
import unittest

from research.compass_queue.overview.compass_queue import encode
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_four import Reader, path, pulse
from research.track_pair_read.overview.track_pair_read_serial import Monitor


class FourTest(unittest.TestCase):
    def test_local_codes(self):
        for m, x in itertools.product(range(3), (False, True)):
            expected = ("001x00100", "100x10000", "010x10000")[m]
            out = "".join(str(int(pulse(m, x, j))) for j in range(9))
            self.assertEqual(out, expected.replace("x", str(int(x))))

    def test_four_states(self):
        for data in itertools.product((False, True), repeat=10):
            a = Monitor()
            for period in (9, 13, 32):
                a.armed = False
                r = Reader()
                for u, bit in enumerate(data):
                    report = a.read(u, bit)
                    for j in range(3 if u == 0 else 0, period):
                        self.assertEqual(r.read(pulse(u%3, bit, j)), report and j == 3)
                    self.assertEqual(r.state, int(a.armed))

    def test_actual_dates(self):
        p = Program(("0",))
        c = clock(p)
        t = c.period*(3 << (32*(c.period+1)))
        self.assertEqual(path(p, t), t-2)
        for j in range(-3, 7):
            if not j:
                continue
            high = j in (-1, 3)
            self.assertEqual(path(p, t+j), t+j+c.blank-int(high))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for direct replay")
    def test_raw_initial_ticks(self):
        p = Program(("1",))
        for w in ("", "1", "01"):
            c = clock(p)
            times = range(2048)
            _, readings = sample(encode(p, w), [(t, path(p, t), 1) for t in times])
            r = Reader()
            for t, cell in zip(times, readings):
                u, j = divmod(t+3, c.period)
                self.assertEqual(cell == "1", pulse(u%3, False, j))
                self.assertFalse(r.read(cell == "1"))
