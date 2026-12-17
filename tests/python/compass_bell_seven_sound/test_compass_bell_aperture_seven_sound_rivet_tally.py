from itertools import product
import unittest

from research.compass_bell_seven_sound.rivet_tally.compass_bell_aperture_seven_sound_rivet_tally import (
    board, date, display, replay, source_tapes, stages, station,
)
from research.watch_head_canal.overview.watch_head_canal import PACKET

INPUTS = ("00", "01", "10", "11")


class Tally(unittest.TestCase):
    def check(self, r, n, through, g, b):
        self.assertEqual(r.controls, (g, b, b))
        self.assertEqual(r.tapes[6], "1" if g else "01")
        self.assertEqual(r.tapes[7], str(b))
        self.assertEqual(r.tapes[8], "1" if b else "")
        self.assertEqual(r.first_packet, None if b else (158, PACKET))
        for delay, clock in ((0, r.source), (1677*(n+1), r.receiver)):
            loss = 30+delay
            self.assertEqual(clock.highs, tuple(range(4, through+1 if b else loss, 13)))
            self.assertEqual(clock.horizontal, None if b else loss)
            self.assertEqual(clock.vertical, None if b else loss+19)

    def test_ordinary(self):
        for bits, n, tail in product(INPUTS, (0, 2), ("0", "110101")):
            g = int(bits[0] != bits[1])
            through = 2400+1677*n
            r = replay(n, bits, through=through, tail=tail)
            self.assertEqual(r.tapes, source_tapes(bits, len(r.tapes)))
            self.assertEqual(len(r.tapes), 9 if g else sum(date(k) <= through
                                                         for k in range(through)))
            self.check(r, n, through, g, 1-g)

    def test_diagnostics(self):
        for bits, head, write in product(INPUTS, (None, 0, 1), (None, 0, 1)):
            g = int(bits[0] != bits[1]) if head is None else head
            b = 1-g if write is None else write
            r = replay(0, bits, through=1950, tail="10111", head=head, write=write)
            self.assertEqual(r.tapes[:6], source_tapes(bits, 6))
            self.check(r, 0, 1950, g, b)

    def test_reference(self):
        s = station(0)
        for bits in INPUTS:
            x = board(0, bits)
            self.assertEqual((x[s+11], x[s+17]), tuple(map(int, bits)))
            rows = list(x.cone(s-1, s+29, 60))
            r = replay(0, bits, through=60)
            for k, w in enumerate(r.tapes):
                packed = sum(v << i for i, v in enumerate(rows[date(k)]))
                self.assertEqual(display(packed, k), w)
            for g in (0, 1):
                a = list(rows[21])
                a[6] = g
                changed = tuple(u ^ (v | w) for u, v, w in zip(a, a[1:], a[2:]))
                actual = list(rows[22])
                actual[7] = 1-g
                self.assertEqual(changed, tuple(actual[1:-1]))

    def test_certificate(self):
        self.assertEqual(len(stages(0x9010, 3)), 32)
        self.assertEqual(len(stages(0x51B10, 6)), 32)


if __name__ == "__main__":
    unittest.main()
