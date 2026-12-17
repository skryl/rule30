from itertools import product
from unittest import TestCase

from research.compass_bell.overview.compass_bell import (Target, body, charge, check_display, decode_program, encode_program, end_data,
                          gain, launch, preview, readout, replay, screen)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, words
from research.watch_head.pilot.watch_head_pilot import BASE, seed


FOUR = Target(Program(("1", "", "", "")), 1)


class TestBell(TestCase):
    def test_header(self):
        self.assertEqual(encode_program(FOUR), 69199)
        for m in range(1, 8):
            for i in range(m):
                p = Target(Program(tuple("10"*r for r in range(m))), i, 19)
                self.assertEqual(decode_program(encode_program(p)), p)
        with self.assertRaises(ValueError):
            decode_program(0)
        with self.assertRaises(ValueError):
            Target(Program(("",)), 1)

    def test_gate_from_native_cones(self):
        for head, j in product(("", "0", "1"), range(8)):
            s = launch(FOUR, 113, j, head)
            mode, display = screen(s % 13)
            check_display(FOUR, j, head, display)
            self.assertEqual(display.pulse, display.inputs == "100")
        for i in range(13):
            t = 32*i+1
            _, (v, w) = sample(BASE, [(t, t+9, 3), (t+1, t+10, 1)], "python")
            self.assertEqual(screen(i)[1].inputs, v)
            self.assertEqual(screen(i)[1].pulse, w == "1")

    def test_full_row_readout(self):
        for size in (1, 2, 3, 4, 5, 13, 35):
            p = Target(Program(tuple("101" if k % 3 == 1 else "" for k in range(size))), size-1)
            z = encode_program(p)
            for j, w in product((0, 1, size-1, size, 72, 401), words(4)):
                s = launch(p, z, j, w)
                self.assertEqual(end_data(body(p, z, j, w)), (len(w), z))
                for t in (0, 1, 31):
                    self.assertEqual(readout(64*s+2*t), (p, j % size, w))
                check_display(p, j, w, screen(s % 13)[1])

    def test_first_clearance_and_append_arithmetic(self):
        for i, j, b, w, v in product(range(4), range(8), "01", words(3), words(2)):
            p = Target(FOUR.program, i)
            z = 2**57+5
            a = launch(p, z, j, b+w)
            c = launch(p, z, j+1, w)
            d = (charge(p, j, b)+preview(p, j+1, w)) << (6*j)
            self.assertEqual(a+d, c)
            self.assertEqual(c, (a//64**(j+1)+1)*64**(j+1))
            e = gain(p, z, j+1+len(w), not w, v)
            self.assertEqual(c+e, launch(p, z, j+1, w+v))

    def test_header_in_patch(self):
        p = Target(Program(("",)), 0)
        _, full = replay(p, "", packed=True, full=True)
        self.assertEqual(replay(p, "", packed=True)[1], full)
        _, steps = replay(FOUR, "1", packed=True)
        self.assertEqual(steps[1].start, 232138298144)
        self.assertTrue(steps[1].pulse)

    def test_written_one(self):
        _, steps = replay(FOUR, "1", full=True)
        self.assertEqual(steps, replay(FOUR, "1")[1])
        self.assertEqual([s.head for s in steps], ["1", "1"])
        self.assertEqual([s.inputs for s in steps], ["101", "100"])
        self.assertEqual([s.pulse for s in steps], [False, True])
        self.assertEqual((steps[0].pop, steps[0].end), (800, 1671968))

    def test_continuous_false_positive(self):
        s = launch(FOUR, 0, 0, "")
        _, (a, b) = sample(seed(s), [(96, 105, 3), (97, 106, 1)], "python")
        self.assertEqual((a, b), ("100", "1"))
        self.assertFalse(replay(FOUR, "")[1][0].pulse)
