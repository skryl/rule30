"""A marked unbounded counter, raw carry paths and a short intervention."""

import unittest

from research.double_tape.probe_counter.double_tape_probe_counter import STEP, calibrate, couple, load, observe
from research.general.orbits.orbits import EXE, sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


class ProbeCounter(unittest.TestCase):
    def test_decoder(self):
        c = calibrate(5)
        self.assertEqual(c.taps, (-12, -16))
        self.assertEqual(["".join(map(str, mask)) for mask in c.masks],
                         ["01001100", "0001110001001010"])
        for a in range(64):
            word = c.word(a)
            self.assertEqual(c.read(word), a % 32)
            self.assertEqual(c.read(word ^ 1), (a+16) % 32)
            for j in (-15, -14, -13, -11, -9):
                self.assertEqual(c.read(word ^ (1 << (j-c.start))), a % 32)

    def test_four_ticks(self):
        # A cone from opening 0 with one return left, at tick 64636.
        c = calibrate(5)
        x = Row("0101111011101011101011", 64620)
        for flip, bits, r in ((None, "01001011111111", 1),
                              ((0, 64621), "10001011111111", 17)):
            result = sample(x, [(4, 64624, 14)], "python", flip=flip)[1][0]
            self.assertEqual(result, bits)
            self.assertEqual(c.read(packed(result)), r)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            calibrate(2)
        with self.assertRaises(ValueError):
            calibrate(4).install(-1, 0)
        with self.assertRaises(ValueError):
            observe(calibrate(3), load(0, 0), 0, flips=(0,))
        with self.assertRaises(ValueError):
            couple(-1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_same_orbit(self):
        x = load(1, 2)
        self.assertEqual(x.start, -6-2*STEP)
        for w in (3, 5, 6):
            c = calibrate(w)
            a, b, d = observe(c, x, 2)
            self.assertEqual((a.residue, b.residue, d.residue), (1, 2, 3))
            self.assertEqual((a.zero, b.zero, d.zero), (False, False, True))
            self.assertEqual((a.written, b.written, d.written), (2, 1, 1))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_top_write_and_wrap(self):
        c = calibrate(5)
        x = c.install(31, 3, left="0111", tail="10")
        normal = observe(c, x, 3)
        edit = observe(c, x, 3, flips=(0,))
        self.assertEqual([v.residue for v in normal], [31, 0, 1, 2])
        self.assertEqual([v.residue for v in edit], [31, 16, 17, 18])
        self.assertEqual([v.raw[1:] for v in normal], [v.raw[1:] for v in edit])
        self.assertEqual([v.wire for v in normal], [v.wire for v in edit])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_coupling(self):
        first = couple(0)
        self.assertEqual((first.taps, first.ages), ((-12, -16), (0, 8)))
        self.assertEqual((first.before, first.after), ((0, 0), (0, 1)))
        self.assertEqual((first.branch, first.tick, first.site, first.changed),
                         (0, 64636, 64621, 1))
        self.assertEqual(sample(load(0, 1), [(64636, 64620, 22)])[1][0],
                         "0101111011101011101011")
        second = couple(1)
        self.assertEqual((second.taps, second.ages), ((-16, -17), (0, 48)))
        self.assertEqual((second.tick, second.site), (64639, 64623))
