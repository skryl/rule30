"""Three-bit contact, triggered second read and fixed-background transport."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_watch_rail as r
from tests.python.track.test_track_spool_spindle_watch_four import raw


class Rail(unittest.TestCase):
    def check(self, a, b, ops, gates="222", control=None, hidden=None, backend="auto", cycles=5):
        _, trace = r.replay(a, b, ops, gates=gates, control=control, hidden=hidden,
                            backend=backend, cycles=cycles)
        row = trace.board.row
        self.assertEqual(row.start+len(row.data), trace.board.drive+8)
        self.assertEqual(trace.board.until % 9, 0)
        self.assertEqual(trace.board.final, -16*(trace.board.until//9))
        self.assertEqual(row.right, "0")
        self.assertEqual(len(row.left), 334)
        for i in range(row.start-334, row.start):
            self.assertEqual(row[i], (r.CARRIER >> (i % 334)) & 1)
        x = a ^ (len(gates)//4 % 2)
        for g in gates:
            b = (int(g) >> b) & 1
        q = 2*x+b
        self.assertEqual(trace.ports[0], raw(q))
        for i, op in enumerate(ops):
            if op.startswith(("t", "c")):
                c = int(op[1]) ^ int(control == i)
                self.assertEqual(trace.controls[i], op[1])
                self.assertEqual(trace.triples[i], f"{r.MARKS[2*q+c]:014b}"[::-1])
                if op[0] == "t":
                    if q < 2:
                        q ^= c
                else:
                    if hidden == i:
                        self.assertEqual(q, c)
                        self.assertEqual(trace.triples[i][:12], raw(3))
                        q = c = 1-c
                    expected = q == 1 and c == 1
                    q = min(2, q+c)
                    data = trace.totals[i]
                    self.assertEqual(data[:12], raw(q))
                    self.assertEqual(data[11:14] == "101", expected)
            elif op != "wait":
                q = int(op[q])
            self.assertEqual(trace.ports[i+1], raw(q))
        self.assertEqual(len(trace.returns), 2*cycles+1)
        for p in trace.returns:
            self.assertEqual(p, raw(q))
            q = 2*(q % 2)+(q//2)
        return trace

    def test_scalar(self):
        self.check(0, 1, ["c1", "0123"], hidden=0, backend="python")

    def test_rail(self):
        x = r.CARRIER
        self.assertEqual(x >> 318, 0xE38E)
        self.assertEqual(x & 3, 0)
        mask = (1 << 334)-1
        for _ in range(9):
            self.assertIn("010", f"{x:0334b}")
            y = x | (x << 334)
            x = (y ^ (y >> 1 | y >> 2)) & mask
        self.assertEqual(x, ((r.CARRIER << 318) | (r.CARRIER >> 16)) & mask)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_all_triples(self):
        for op in ("t0", "t1", "c0", "c1"):
            for a, b in itertools.product((0, 1), repeat=2):
                ops = [op, "0132", "t1", "c0"]
                self.check(a, b, ops)
                self.check(a, b, ops, control=0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_extra_site(self):
        for e in range(2):
            ops = ["wait", "0123", f"c{e}", "t0", "3210"]
            standard = self.check(0, e, ops)
            switched = self.check(0, e, ops, hidden=2)
            self.assertEqual(standard.board, switched.board)
            self.assertEqual(standard.triples[2], switched.triples[2])
            self.assertEqual(standard.ports[:3], switched.ports[:3])
            self.assertNotEqual(standard.returns[0], switched.returns[0])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_deep(self):
        self.check(1, 0, ["c0", "c1", "t0", "1230", "wait"]*5, "2120212", cycles=120)
        self.check(0, 0, [], "31312131012", cycles=200)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_inputs(self):
        u = self.check(0, 0, ["c1", "0123"]).board
        v = self.check(0, 1, ["c1", "0123"]).board
        self.assertEqual(u.drive, v.drive)
        self.assertEqual(u.row.start, v.row.start)
        self.assertEqual([u.row.start+i for i, (a, b) in enumerate(zip(u.row.data, v.row.data))
                          if a != b], [u.drive+6, u.drive+7])

    def test_bad(self):
        for ops, keywords in ((["t0"], {"hidden": 0}), (["0123"], {"control": 0}),
                              (["0334"], {}), (["c0"], {"control": 0, "hidden": 0})):
            with self.assertRaises(ValueError):
                r.replay(0, 0, ops, **keywords)
