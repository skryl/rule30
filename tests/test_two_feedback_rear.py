from itertools import product
from pathlib import Path
import re
import unittest

from research.general.recurrent.recurrent import _evolve
from research.general.recurrent.recurrent_flow import BASE
from research.two_feedback.rear.two_feedback_rear import (
    MASK, PACKETS, READ, WIDTH, WRITE, board, check_prefix, delayed, packet, replay,
)


class RearTest(unittest.TestCase):
    def test_tables(self):
        lean = Path(__file__).resolve().parents[1] / "Rule30"
        codes = (lean / "TwoFeedbackRearCodes.lean").read_text()
        chunks = re.findall(r"chunk\d+ : List Nat := \[([^\]]+)\]", codes)
        self.assertEqual(tuple(int(z) for w in chunks for z in w.split(",")), READ)
        slots = (lean / "TwoFeedbackRear.lean").read_text()
        self.assertEqual(tuple(int(z, 16) for z in re.findall("0x[0-9a-f]+", slots)), PACKETS)
        far = (lean / "RecurrentFar.lean").read_text()
        words = [int(z, 16) for z in re.findall("0x[0-9a-f]+", far)]
        self.assertEqual(tuple(words[(7+2*i) % 16] & MASK for i in range(8)), PACKETS)

    def test_shields(self):
        for q in READ+(WRITE,):
            for a in range(2):
                z = (q << 1) | a
                expect = _evolve(z, 10) & 127
                for b in range(128):
                    self.assertEqual(_evolve(z | (b << 20), 10) & 127, expect)

    def test_widths(self):
        def verify(z, n, commands, clocks, expect):
            out, width = check_prefix(z, n, commands, clocks)
            self.assertGreaterEqual(width, WIDTH)
            self.assertEqual(out, expect)

        for pc, h in product(range(2), repeat=2):
            verify(BASE | (pc << 21) | (h << 24), 1000, (), 258, packet(0, pc, h))
            for y in range(2):
                z = packet(y, pc, h)
                self.assertEqual((z ^ packet(y, pc, 1-h)) % (1 << 365), 0)
                verify(z, WIDTH, (), 8, packet(y, pc, 1-h))
                verify(z, WIDTH, (WRITE,), 163, packet(0, 1, y | pc))
                d = int(not pc or (not y and h))
                verify(z, WIDTH, READ, 174, packet(0, d, d))

    def test_tape_and_raw_inputs(self):
        prefix = board(0, 0, 1)
        for pc, h in product(range(2), repeat=2):
            extended = board(pc, h, 3)
            self.assertEqual(extended.data[-len(prefix.data):-WIDTH], prefix.data[:-WIDTH])
            diff = [i for i in range(WIDTH) if extended[i] != prefix[i]]
            self.assertEqual(diff, ([21] if pc else []) + ([24] if h else []))

    def test_closed_orbit(self):
        for pc, h in product(range(2), repeat=2):
            for n, sample in enumerate(replay(pc, h, 3)):
                self.assertEqual(sample.tick, 3354+4030*n)
                self.assertEqual(sample.center, -1548-1860*n)
                self.assertEqual((sample.y, sample.pc, sample.rear), (0, pc, h))
                pc = h = 1-(pc & h)

    def test_delayed_inversion(self):
        for y, pc, h in product(range(2), repeat=3):
            for invert in (False, True):
                _, mid, out = delayed(y, pc, h, 10, invert)
                self.assertEqual(mid.tick, 4212)
                self.assertEqual((mid.y, mid.pc, mid.rear, mid.tap), (0, 1, y | pc, y | pc))
                d = int(not (y | pc)) ^ invert
                self.assertEqual((out.y, out.pc, out.rear), (0, d, d))
