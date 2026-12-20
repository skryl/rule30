"""Physical first hits for signed duration, conditional carry and a one-cell edit."""

from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_axle_dial_meter as meter


def expected(program, b, change):
    b ^= change == -1
    total = 0
    for i, (op, d, sign) in enumerate(program):
        b = op >> (2*b+(d ^ (i == change))) & 1
        total += sign*b
    return total, b


class Meter(unittest.TestCase):
    def test_clock(self):
        for i, x in enumerate(meter.STOCK):
            self.assertEqual((x >> 19 & 1)+2*(x >> 3 & 1), i)
            y = x | 0x1C4071 << 24
            for _ in range(12):
                y ^= y >> 1 | y >> 2
            self.assertEqual(y & 0xFFFFFF, meter.STOCK[(i+1) % 4])
        self.assertEqual(len(meter.WORDS), 8)
        with self.assertRaises(ValueError):
            meter.record(6, 0, 2)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for complete source runs")
    def test_all_signatures(self):
        marks = set()
        for k, b in product(range(4), range(2)):
            script = [(10, 1, 1)]*k+[(10, b, 0)]
            board = meter.layout("00100", "1", script)
            r = meter.observe(board)
            self.assertEqual((r.delay, r.residue, r.incoming, r.total), (k, k, b, k+b))
            self.assertEqual(r.toggled, (k+b) % 4 != 0)
            self.assertEqual(r.tick, board.nominal+12*k+27)
            marks.add(r.word)
        self.assertEqual(marks, set(meter.WORDS))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for signed first-hit trials")
    def test_signed(self):
        for script in ([], [(6, 0, 1)]*3, [(6, 0, -1)]*5,
                       [(f, f % 2, f % 3-1) for f in range(16)]):
            for b in range(2):
                board = meter.layout(f"00{b}00", "101", script)
                for change in ([None, -1, 0, len(script)//2] if script else [None, -1]):
                    flip = meter.edit(board, script, change) if change is not None else None
                    r = meter.observe(board, flip=flip)
                    d, c = expected(script, b, change)
                    self.assertEqual((r.delay, r.residue, r.incoming, r.total), (d, d % 4, c, d % 4+c))
                    self.assertEqual(r.toggled, (d+c) % 4 != 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for diagonal scan")
    def test_first_changed(self):
        script = [(6, 0, 1)]*3
        board = meter.layout("00100", "1", script)
        first = meter.observe(board)
        second = meter.observe(board, flip=meter.edit(board, script, 1))
        self.assertEqual((first.word, first.tick, first.total), ("1010101100", 13263, 4))
        self.assertEqual((second.word, second.tick, second.total), ("1011011011", 13239, 1))
        with self.assertRaises(ValueError):
            meter.detect(board.row, first.tick-1)


if __name__ == "__main__":
    unittest.main()
