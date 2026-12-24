import unittest
from itertools import product

from research.coupler.stripe_switch.coupler_stripe_switch import BASE
from research.coupler.stripe_switch.coupler_stripe_switch_register import (
    PACKET, TOKENS, check, first, load, replay, run, slots,
)
from research.general.orbits.orbits import EXE


class RegisterTests(unittest.TestCase):
    def test_independent_inputs(self):
        entries = slots((1, 2, 0, 2), 3)
        self.assertEqual(entries, {40: 0, 80: 3, 24: 5, 96: 6})
        a = load(entries, "010")
        b = load(entries, "101")
        self.assertEqual(a.data[:3], "010")
        self.assertEqual(b.data[:3], "101")
        self.assertEqual(a.data[3:], b.data[3:])
        self.assertEqual(a.left, b.left)
        for j in range(-980, 305):
            self.assertEqual(a[j], int(BASE[j % 980]))

    def test_idle_and_first(self):
        for i, token in enumerate(TOKENS):
            self.assertEqual(int(token[:2], 2), i)
            self.assertNotIn(token, BASE+BASE[:11])
        _, frames = run({}, "101", 3920, "python")
        self.assertIsNone(first(frames))
        self.assertEqual(frames[0], frames[-1])
        expected = (3920-11, 0, *check("011", 0))
        self.assertEqual(replay((0, 0, 0, 0), "011", "python")[1], expected)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for all register inputs")
    def test_all(self):
        for lane in range(4):
            counts = tuple(int(j < lane) for j in range(4))
            images = set()
            for bits in product("01", repeat=3):
                word = "".join(bits)
                report = replay(counts, word)[1]
                self.assertEqual(report, (3920*(lane+1)-11, lane, *check(word, lane)))
                images.add(report[2:5])
            self.assertEqual(len(images), 8)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for wider input")
    def test_longer_memory(self):
        t, p, *data = replay((1, 1, 0, 1), "10101")[1]
        self.assertEqual((t, p), (490*32*3-11, 2))
        self.assertEqual(tuple(data), check("10101", p))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            slots((0, 0, 0, 0), 2)
        with self.assertRaises(ValueError):
            load({0: PACKET[0]}, "101")
        with self.assertRaises(ValueError):
            first([TOKENS[0]])
