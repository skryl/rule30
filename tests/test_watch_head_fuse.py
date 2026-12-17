import unittest
from itertools import product

from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Program, words
from research.watch_head.fuse import watch_head_fuse as fuse


class Fuse(unittest.TestCase):
    def test_independent_fields(self):
        self.assertEqual(fuse.cards(), [(1, 1, 208)])
        for d, u in product(range(2), repeat=2):
            bits = fuse.tile(d, u)
            self.assertEqual(len(bits), 240)
            self.assertEqual(bits[:170], fuse.WALL[:170])
            self.assertEqual(bits[170:210], fuse.tile(0, u)[170:210])
            self.assertEqual(bits[210:], fuse.tile(d, 0)[210:])
        with self.assertRaises(ValueError):
            fuse.install("01", "0")
        with self.assertRaises(ValueError):
            fuse.tile(2, 0)

    def test_unedited_light_cones(self):
        for d, u in product("01", repeat=2):
            x = fuse.install(d, u)
            history = list(x.cone(-19, 7, 15))
            _, sampled = sample(x, [(t, -19, 27) for t in range(16)])
            self.assertEqual(sampled, ["".join(map(str, row)) for row in history])
            self.assertEqual(sampled[15][13:22] == fuse.ALARM, d == u == "1")

    def test_every_join(self):
        for d, u, e, v in product("01", repeat=4):
            x = fuse.install(e+d, v+u)
            self.assertEqual(cone(x, x.start-240, x.start), fuse.WALL)
            self.assertEqual(cone(x, 17, 17+240), fuse.WALL)
            _, rows = sample(x, [(t, x.start+t, 253) for t in range(16)])
            for bits in rows[:-1]:
                self.assertNotIn(fuse.MARKER, bits)
                self.assertNotIn(fuse.ALARM, bits)
            if d == u == "1":
                self.assertEqual(rows[15][208:222], fuse.MARKER)
                self.assertEqual(rows[15][202:211], fuse.ALARM)
            else:
                self.assertEqual(rows[15][:240], rows[0][:240])

    def test_written_value_diagnostic(self):
        for d, u in product("01", repeat=2):
            _, visits, report = fuse.replay(d, u, diagnostic=True)
            self.assertEqual(visits[0].written, str(int(u == "0" or d == "1")))
            self.assertEqual(report, 15 if d == u == "1" else None)

    def test_all_normal_predecessors(self):
        ordinary = ("00", "01", "10")
        for a, b, c in product(ordinary, ordinary, ordinary+("11",)):
            program, word = ("".join(s) for s in zip(a, b, c, strict=True))
            _, visits, report = fuse.replay(program, word)
            self.assertEqual(len(visits), 3)
            self.assertEqual(report, 495 if c == "11" else None)

    def test_first_pass(self):
        p = Program(("010", "", "11"))
        for w in words(3):
            for mark in range(len(p.rules)):
                track = fuse.phase(p, mark, w)
                _, _, report = fuse.replay(track, w)
                first = next((i for i, (q, data) in enumerate(p.states(w, len(w)))
                              if i < len(w) and q == mark and data.startswith("1")), None)
                self.assertEqual(report, None if first is None else 240*first+15)

    def test_arbitrary_later_records(self):
        for v in words(2):
            p = "0101"+v
            w = "1011"+v[::-1]
            _, visits, report = fuse.replay(p, w)
            self.assertEqual((len(visits), report), (4, 735))
            fuse.check_return(p, w, 64)

    @unittest.skipUnless(EXE.is_file(), "long unedited native observation")
    def test_extended_silence_and_report(self):
        d, u = "01"*32+"1", "10"*32
        for final in "01":
            _, events, report = fuse.replay(d, u+final)
            self.assertEqual(len(events), 65)
            self.assertEqual(report, 15375 if final == "1" else None)
            fuse.check_return(d, u+final, 1024)
