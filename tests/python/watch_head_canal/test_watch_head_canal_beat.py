"""The first physical alarm is on the source command itself."""
from unittest import TestCase, skipUnless

from research.watch_head_canal.beat import watch_head_canal_beat as b
from research.general.orbits.orbits import EXE, rewind, sample


class Beat(TestCase):
    def test_zero(self):
        self.assertEqual(b.replay(0, 0, "", backend="python"),
                         b.Report("python", None, None, 4, 123))

    def test_phase(self):
        for limit in (21, 57, 201):
            x = b.install(limit, [], "python")
            drive = "0"*limit+b.SHUT
            more = rewind(drive, "1"+b.WALL*(1+len(x.data)//138+2), len(x.data)+276,
                          "python")
            self.assertEqual(more, b.WALL[::-1]*2+x.data)
            _, trace = sample(x, ((t, 0, 1) for t in range(limit+55)), "python")
            self.assertEqual("".join(trace), drive+"111111110100"*2)
        with self.assertRaises(ValueError):
            b.west(22)

    def test_closure(self):
        for pins, expected in (([19, 20, 3], 3), ([20], 20), (range(21, 201), None)):
            x = b.install(21, pins)
            _, trace = sample(x, ((t, 0, 2) for t in range(330)))
            self.assertEqual(next((t for t, v in enumerate(trace) if v == "01"), None),
                             expected)

    @skipUnless(EXE.is_file(), "requires orbit_fast")
    def test_generated(self):
        for mask, n, first in (("1", 1, 24783), ("0", 1, None), ("1", 0, None),
                               ("001", 3, 232215), ("011", 3, 212091), ("001", 2, None)):
            r = b.replay((len(mask)+1).bit_length()-1, n, mask)
            self.assertEqual((r.source, r.first), (first, first))
            self.assertEqual(r.visits, ((first or r.through)-15)//36+1)

    @skipUnless(EXE.is_file(), "requires orbit_fast")
    def test_one_bit(self):
        on, off = (b.encode(b.series.seed(1, 1, m)) for m in ("1", "0"))
        self.assertEqual((on.left, on.right, on.start), (off.left, off.right, off.start))
        t = 24783
        self.assertEqual([i for i, (x, y) in enumerate(zip(on.data, off.data, strict=True),
                                                       start=on.start) if x != y], [1+t])
        for row, want in ((on, "00"), (off, "01")):
            _, result = sample(row, [(t, 0, 2)], flip=(t-1, 2))
            self.assertEqual(result, [want])
