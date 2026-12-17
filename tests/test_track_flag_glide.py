import itertools
import unittest

from research.compass_queue.overview.compass_queue import encode
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program
from research.track_flag.glide.track_flag_glide import Reader, address, centers, lens
from research.track_pair_read.overview.track_pair_read import plan, written
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import Monitor, appointment, base, proposal


class GlideTest(unittest.TestCase):
    def test_addresses_and_travel(self):
        for program in (Program(("",)), Program(("0",)), Program(("1",))):
            c = clock(program)
            self.assertEqual(address(program, 0), c.blank)
            for z in ("", "0", "11"):
                start = base(c.period, z)
                wait, k = plan(program, proposal(z))
                for i in (0, 7, (8*c.period << k)-1):
                    epoch = start+i
                    events = [(c.period*(3 << (2*epoch)), 0)] if not i else []
                    for a in (False, True):
                        delay = wait//c.period + ((3 if a else 7) << k)
                        events.append((c.period*appointment(epoch, delay, a), i+1))
                    self.assertEqual(list(centers(c, epoch)), events)
                    for t, d in events:
                        self.assertEqual(address(program, t), t-2-d)
                        velocity = (-2, -1, 1)[t//c.period % 3]
                        self.assertEqual(address(program, t-1), t-2-d-velocity)
                        width = c.blank+2+d
                        self.assertEqual(address(program, t+width), t+width+c.blank)
                        for j in (-width-2, -width, -width+3, -2, 0, width-1, width):
                            x, y = (address(program, t+j+delta) for delta in (0, 1))
                            self.assertIn(y-x, (0, 1, 2))
                            if y == x+1:
                                self.assertEqual(y, t+j+1+c.blank)

    def test_single_step_uniqueness(self):
        for old in range(1 << 15):
            # West is the low bit, so reversing each neighborhood gives rule 86.
            prediction = sum((86 >> (old >> j & 7) & 1) << j
                             for j in range(13))
            for v in (-2, -1, 0, 1, 2):
                now = (prediction >> (v+2) & 511) << 3
                actual = lens(old, now)
                if actual is not None:
                    self.assertEqual(actual, v)
                    self.assertIn(v, (-2, -1, 1))
                    self.assertTrue(now & 8)

    def test_clockless_register(self):
        for bits in itertools.product((False, True), repeat=9):
            a, b = Reader(), Monitor()
            for j, bit in enumerate(bits):
                self.assertFalse(a.accept(None))
                self.assertEqual(a.accept((-2, -1, 1)[j % 3] if bit else None),
                                 b.read(j, bit))

    def test_travel_on_raw_orbit(self):
        p = Program(("00",))
        x = encode(p, "")
        _, views = sample(x, [(t, address(p, t)-3, 15) for t in range(100)])
        r = Reader()
        self.assertFalse(any(r.read(int(v[::-1], 2)) for v in views))
        self.assertFalse(r.armed)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the two raw photographs")
    def test_reduced_dates(self):
        # Appendant 00 has the same five-cell stripe as both universal tables.
        p = Program(("00",))
        period = clock(p).period
        for w in ("", "0", "1"):
            x = encode(p, w)
            for h in ("", "0"):
                start, j = plan(p, h)
                width = 8*period << j
                pairs = {}
                for v, t, size in ((-2, period, 1), (1, start+(3*period << j), width),
                                   (-1, start+(7*period << j), width)):
                    lo = t-2-(0 if v == -2 else size)-3
                    _, views = sample(x, [(t-1, lo-v, size+14), (t, lo, size+14)])
                    pairs[v] = [lens(*(int(s[i:i+15][::-1], 2) for s in views))
                                for i in reversed(range(size))]
                self.assertEqual(pairs[-2], [-2])
                reader = Reader()
                self.assertFalse(reader.accept(-2))
                found = False
                for veto, report in zip(pairs[-1], pairs[1]):
                    self.assertFalse(reader.accept(veto))
                    found |= reader.accept(report)
                self.assertEqual(found, h == w+written(p, h))
