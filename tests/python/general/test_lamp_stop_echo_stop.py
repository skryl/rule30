from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import echo_stop as lib
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row


class EchoStop(TestCase):
    def test_chip(self):
        self.assertFalse(lib.fires("0"*26))
        with self.assertRaises(ValueError):
            lib.fires("0"*25)
        for word in ("110010", "10001001110", "101"):
            x = Row(word*8)
            _, v = lib.sample(x, [(0, 0, 26), (12, 12, 2)], "python")
            self.assertEqual(lib.fires(v[0]), v[0][:2] != v[1])

    def test_reject(self):
        with self.assertRaises(ValueError):
            lib.board(-1)
        with self.assertRaises(ValueError):
            lib.observe(lib.board(None), -1)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_delays(self):
        live = lib.board(None)
        self.assertEqual((len(live.left), len(live.right)), (632, 20))
        reference = lib.observe(live, 14000)
        self.assertFalse(reference.reports)
        self.assertFalse(reference.breaks)
        for b in (*range(56), 56, 57, 121, 153):
            with self.subTest(b=b):
                row = lib.board(b)
                self.assertEqual((row.start, row.left, row.right),
                                 (live.start, live.left, live.right))
                start = lib.start(b)
                v = lib.observe(row, start+5335)
                self.assertTrue(v.reports and v.reports[0] >= start)
                self.assertTrue(any(start+1440 <= t <= start+2887 for t in v.reports))
                self.assertTrue(v.breaks and v.breaks[0] >= start+12)
                if b == 57:
                    self.assertEqual((v.reports[0], v.breaks[0]), (3273, 5369))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_gate(self):
        for u, v in product(range(2), repeat=2):
            op = lib.fork.Op(u, v, 0, 0)
            observed = lib.gate(op, 10000)
            wanted = bool(u or not v)
            self.assertEqual(bool(observed.breaks), wanted)
            self.assertEqual(bool(observed.reports), wanted)
            if not wanted:
                diagnostic = lib.gate(op, 10000, flip=True)
                self.assertEqual(diagnostic.breaks[0], 7595)


if __name__ == "__main__":
    main()
