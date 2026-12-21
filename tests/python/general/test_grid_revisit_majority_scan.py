import unittest

from research.general.grid_revisit import grid_revisit_majority_scan as scan
from research.general.grid_revisit.grid_revisit_majority_lever import memory


def writes(i, b, length):
    # Reference recurrence from the clock code, independent of board simulation.
    x = (memory(i, length) << 2) | ((1-b) << 1)
    cells = []
    while len(cells) < length:
        x = (x ^ ((x << 1) | (x << 2))) >> 2
        cells.extend((str(x & 1), str((x >> 1) & 1)))
    return "".join(cells[:length])


class SweepTests(unittest.TestCase):
    def test_linear(self):
        w = (1, 0, 2)
        panel = scan.install(w, 96*sum(w))
        row = panel.row(0)
        self.assertEqual(len(row.data), 2237+534*len(w)+704*sum(w))
        self.assertEqual(row.start, 1-len(row.data))
        for r, site in enumerate(panel.pins):
            other = panel.row(1 << r)
            self.assertEqual([p+row.start for p, (x, y) in
                              enumerate(zip(row.data, other.data)) if x != y], [site])
            self.assertEqual((row[site], other[site]), (0, 1))
        for r in range(8):
            log = scan.replay(w, r, 0)
            self.assertLessEqual(log.tick+len(log.writes)//2+1,
                                 1543+360*len(w)+480*sum(w))
            self.assertEqual(log.first() is None, (r & 5) == 0)

    def test_decode(self):
        w = (1, 2, 4, 8)
        for bit in (0, 1):
            table = {}
            for value in range(16):
                result = scan.replay(w, value, bit, last=18)
                self.assertEqual(result.marker, 1-bit)
                self.assertEqual(result.writes, writes(value, bit, 19))
                self.assertEqual(result.first(),
                                 None if not value else scan.index((value & -value).bit_length()-1))
                table[value] = result.code(4)
            for a in table:
                for b in table:
                    for k in range(5):
                        self.assertEqual(table[a][:k] == table[b][:k], a%(1 << k) == b%(1 << k))

    def test_reuse(self):
        for bit in (0, 1):
            for r in (0, 1, 2, 5, 10):
                result = scan.replay((), 0, bit, last=21, flip=r)
                self.assertEqual(result.writes[1::2],
                                 str(1-bit)*r + str(bit)*(11-r))
            base = scan.replay((16,), 1, bit, last=11)
            for r in range(4):
                edited = scan.replay((16,), 1, bit, last=11, flip=r)
                self.assertEqual(edited.writes[1:8:2], str(1-bit)*r + str(bit)*(4-r))
                self.assertEqual(edited.writes[9::2], base.writes[9::2])

    def test_oscillator(self):
        result = scan.replay((), 0, 0, last=49)
        self.assertIsNone(result.broken())
        self.assertEqual(result.oscillator[2:], ("00", "01")*12 + ("00",))
        for x in range(1, 16):
            log = scan.replay((1, 2, 4, 8), x, 0, last=17)
            self.assertEqual(log.broken(), log.first()//2+1)
        for j in range(1, 10):
            edited = scan.replay((), 0, 0, last=25, flip=j)
            self.assertEqual(edited.broken(), j)

    def test_python(self):
        for bit in (0, 1):
            v = scan.replay((1,), 1, bit, last=17, backend="python")
            self.assertEqual(v.writes, writes(1, bit, 18))

    def test_domain(self):
        for extra in (dict(flip=-1), dict(flip=2, last=2), dict(last=-1)):
            with self.assertRaises(ValueError):
                scan.replay((), 0, 1, **extra)
        with self.assertRaises(ValueError):
            scan.replay((), 0, 2)
