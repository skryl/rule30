import unittest

from research.compass_queue.overview.compass_queue import encode
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program
from research.track_flag.glide.track_flag_cruise import Reader, address, decode, lens
from research.track_flag.glide.track_flag_glide import centers
from research.track_pair_read.overview.track_pair_read import plan, written
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import base


MOVES = ((0, 0, 1), (0, 2, 1), (2, 0, 1))


class CruiseTest(unittest.TestCase):
    def test_three_step_words(self):
        for p in (Program(("",)), Program(("0",)), Program(("1",))):
            c = clock(p)
            self.assertEqual(address(p, 0), c.blank)
            for z in ("", "0", "10"):
                start = base(c.period, z)
                for i in (0, 3, 31, 8*c.period-1):
                    for t, d in centers(c, start+i):
                        self.assertEqual(address(p, t), t-2-d)
                        at = [address(p, t+j) for j in range(-4, 3)]
                        self.assertEqual(tuple(y-x for x, y in zip(at, at[1:])),
                                         (0, *MOVES[t//c.period % 3], 2, 2))
                        width = c.blank+2+d
                        for j in (-width-4, -width-3, -width, width-1, width, width+1):
                            x, y = (address(p, t+j+delta) for delta in (0, 1))
                            self.assertIn(y-x, (0, 1, 2))
                            if y == x+1:
                                self.assertEqual(y, t+j+1+c.blank)

    def test_false_positives(self):
        # Every 17-cell Rule 30 image, including ones with several alignments.
        for image in range(1 << 17):
            # Recover a predecessor, choosing the easternmost two bits low.
            old = 0
            for j in reversed(range(17)):
                old |= ((image >> j & 1) ^ bool(old >> (j+1) & 3)) << j
            for v in range(3):
                now = (image >> v & 32767) << 1
                self.assertIn(lens(old, now), (None, v))

    def test_uninterrupted_ordinary_ticks(self):
        p = Program(("00",))
        x = encode(p, "")
        _, views = sample(x, [(t, address(p, t)-3, 19) for t in range(100)])
        reader = Reader()
        self.assertFalse(any(reader.read(int(v[::-1], 2)) for v in views))
        self.assertFalse(reader.armed)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the reduced photographs")
    def test_reduced_dates(self):
        p = Program(("00",))
        period = clock(p).period
        for w in ("", "0", "1"):
            x = encode(p, w)
            for h in ("", "0"):
                start, j = plan(p, h)
                width = 8*period << j
                pairs = {}
                for kind, t, size in ((0, period, 1), (2, start+(3*period << j), width),
                                      (1, start+(7*period << j), width)):
                    lo = t-2-(0 if kind == 0 else size)-3
                    _, views = sample(x, [(t-3+k, lo-sum(MOVES[kind][k:]), size+18)
                                          for k in range(4)])
                    pairs[kind] = []
                    for i in reversed(range(size)):
                        images = [int(s[i:i+19][::-1], 2) for s in views]
                        sequence = [lens(a, b) for a, b in zip(images, images[1:])]
                        symbol = decode(images[-1] & 8, *sequence)
                        self.assertIn(symbol, (None, (-2, -1, 1)[kind]))
                        pairs[kind].append(symbol)
                self.assertEqual(pairs[0], [-2])
                first = next(v for pair in zip(pairs[1], pairs[2]) for v in pair
                             if v is not None)
                self.assertEqual(first == 1, h == w+written(p, h))
