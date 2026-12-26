from unittest import TestCase, skipUnless

from research.general.complexity.succinct import Copies, Join, Lit, encode
from research.general.complexity.succinct_complex_first import (
    EXE, Report, alarm, coded_size, expand, fields, finger, mirror, quantified,
)


class SuccinctFirstTest(TestCase):
    def test_print(self):
        u = Join(Copies(2, Lit("01")), Lit("0"))
        v = Join(Lit("1"), Copies(4, Lit("0")))
        for w in (u, v):
            self.assertEqual(mirror(mirror(w)), w)
        for a, b in ((u, v), (v, u), (Lit(""), Lit("")), (Lit("1"), Lit("0"))):
            p = Report.print(a, b)
            x = p.row()
            commands = "".join(fields(int(c), int(d)) for c, d in zip(expand(a), expand(b)))
            reference = alarm.station(10*a.width).load(commands)
            self.assertEqual(x.data, "1"+reference.data)
            self.assertEqual(x.start, reference.start-1+alarm.LEFT)
            for w in (p.data, p.mask):
                self.assertEqual(coded_size(w), len(encode(w)))
            for j in [x.start, x.start-1, x.start+1, p.supply.anchor, p.supply.anchor+1,
                      *(p.supply.anchor-6591-finger.WIDTH*i for i in range(10*a.width))]:
                self.assertEqual(x[j], p.at(j))

    def test_checked(self):
        for a, b, answer in (("1", "0", 0), ("1", "1", 1), ("0010", "1111", 0),
                             ("0000", "1111", 1), ("", "", 0)):
            p = Report.print(Lit(a), Lit(b))
            self.assertEqual(p.validate(), answer)
        p = Report.print(Lit("01"), Lit("10"))
        v = expand(p.data)
        for j in (1, 55555, len(v)-1):
            with self.assertRaises(ValueError):
                Report(Lit(v[:j]+str(1-int(v[j]))+v[j+1:]), p.mask).validate()
        with self.assertRaises(ValueError):
            Report.print(Lit("1"), Lit("11"))

    def test_far(self):
        c = quantified("x", [("all", "x")])
        p = Report.print(*c.words())
        self.assertEqual((coded_size(p.data), coded_size(p.mask)), (408951129, 430827))
        for j in (0, 17, 2062, 4095):
            k = c.start+j*c.stride
            origin = p.supply.anchor-6591-10*finger.WIDTH*k
            self.assertEqual(p.at(origin-4*finger.WIDTH), c.reference(j))
            self.assertEqual(p.at(origin-5*finger.WIDTH), 1)
        self.assertEqual(p.at(p.supply.anchor+1-p.data.width), 1)
        self.assertEqual(p.at(p.supply.anchor-p.data.width), 0)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_replay(self):
        for enable, t, output in (("0", 255766, 0), ("1", 255598, 1)):
            p = Report.print(Lit("1"), Lit(enable))
            used, when, word, result = p.replay()
            self.assertIn(used, ("avx512", "avx2"))
            self.assertEqual((when, word, result), (t, str(1-output)+alarm.BELL, output))
