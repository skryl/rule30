from itertools import product
from unittest import TestCase

from research.compass.ring.compass_ring import (BASE, LINES, PILOT, TRIPLES, Observer, bank, body, clipped,
                          encode, launch, replay, verify)
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program
from research.watch_head.pilot.watch_head_pilot import P, panel


class TestCompassRing(TestCase):
    def test_residues(self):
        for n in range(8):
            for letters in product("01", repeat=n):
                w = "".join(letters)
                self.assertEqual(body(w) % 2, 0)
                self.assertEqual(body(w) % 13, {"": 12, "0": 7, "1": 9}[w[:1]])
                for j in (0, 1, 2, 80, 321):
                    x = panel(launch(j, w) % 13)
                    self.assertEqual(x[2], int(not w))
                    self.assertEqual(x[15], int(w[:1] == "0"))
                    self.assertEqual(x[142], int(w[:1] == "1"))
                    self.assertEqual(TRIPLES[cone(x, 70, 73)], (j % 3, w[0]) if w else None)
                    self.assertEqual(tuple(x[i] for i in LINES),
                                     tuple(int(j % 3 == k and w[:1] == "1") for k in range(3)))

    def test_recode(self):
        for b in ("0", "1"):
            for v in ("0", "1", "10", "01", "111001"):
                for prefix in ("", "00", "11", "010101", "1"*100, "0"*97):
                    for j in (0, 1, 320):
                        scale = 16**(j+len(prefix))
                        old = launch(j, prefix+b)
                        new = launch(j, prefix+b+v)
                        residue = old-scale*body(b)
                        self.assertTrue(1 <= residue <= scale)
                        self.assertEqual(new, scale*body(b+v)+residue)
                        self.assertEqual(new-old, scale*(body("0"+v)-body("0")))

    def test_strip(self):
        for w in ("", "0", "1"):
            x = encode(w)
            t = P*launch(0, w)+1
            y = clipped(BASE, t, 64)
            self.assertEqual(cone(x, -64, 600), cone(y, -64, 600))
            verify(BASE, {(t, -64, len(y.data)): y.data}, 64, chunk=347)

    def test_raw_false_positive(self):
        x = encode("")
        observer = Observer(x, bank(PILOT))
        e = observer.observe()
        self.assertIsNone(e.head.bit)
        self.assertEqual(e.head.lines, (0, 0, 0))
        t = 12*P
        self.assertEqual(sample(x, [(t, t+119, 1)])[1], ["1"])

    def test_renewal(self):
        _, events = replay(Program(("1", "", "")), "1", steps=3)
        self.assertEqual([e.head.lines for e in events], [(1, 0, 0), (0, 1, 0), (0, 0, 0)])
        self.assertEqual([e.head.bit for e in events], ["1", "1", None])
        self.assertEqual([e.end for e in events], [98400, 99936, 99936])

    def test_zeroes_and_mark(self):
        _, events = replay(Program(("", "", "")), "01", steps=3)
        self.assertEqual([e.head.bit for e in events], ["0", "1", None])
        self.assertEqual(events[1].head.lines, (0, 1, 0))
        self.assertEqual(events[1].count, 0)
        self.assertEqual(events[1].head.tick, 288)

    def test_shape(self):
        self.assertEqual(bank(PILOT)[0], (3234, body("010")-208, body("110")-208))
        self.assertIsNone(bank(PILOT)[2])
        for call in (lambda: bank(Program(("",))), lambda: body("2"), lambda: launch(-1, ""),
                     lambda: replay(PILOT, "0", 0), lambda: verify(BASE, {}, 8)):
            with self.assertRaises(ValueError):
                call()
