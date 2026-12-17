from itertools import product
from pathlib import Path
import re
import unittest

from research.general.recurrent.recurrent import _evolve
from research.two_feedback.overview.two_feedback_compile import fast
from research.two_feedback.five.two_feedback_five import MAPS, SLOTS
from research.two_feedback.serial.two_feedback_serial import (
    HEAD, adaptive, address, clock, impulse, next_slot, position, replay, tape,
)


class SerialTest(unittest.TestCase):
    def test_dwell(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "TwoFeedbackFiveDwell.lean"
        head = int(re.search(r"0x[0-9a-f]+", path.read_text()).group(), 16)
        self.assertEqual(head, int(HEAD, 2))
        d = 27000
        z = _evolve(int(clock(d), 2), 13)
        self.assertEqual(z % (1 << (d-19)), int(clock(d-19), 2))

    def test_positions(self):
        self.assertEqual([position(k) for k in range(7)],
                         [0, 6, 107, 1368, 17094, 213265, 2660231])
        for p in range(1, 1000):
            q = next_slot(p)
            self.assertEqual((q-p) % 5, 1)
            self.assertLessEqual(939+711*(p+1), 57*q)
            self.assertLessEqual(57*q, 711*p+5354)
        for k in range(4):
            self.assertEqual(clock(-address(k))[-1], "0")

    def test_isolation(self):
        d = 57*(position(2)+1)
        basis = []
        for k in range(3):
            x = int(tape(lambda j: j == k, d), 2) ^ int(clock(d), 2)
            self.assertTrue(x)
            self.assertTrue(all(x & y == 0 for y in basis))
            basis.append(x)
        for word in product(range(2), repeat=3):
            z = int(clock(d), 2)
            for k, bit in enumerate(word):
                if bit:
                    z ^= basis[k]
            content = tape(word.__getitem__, d)
            self.assertEqual(int(content, 2), z)
            self.assertEqual(tuple(int(content[-address(k)-1]) for k in range(3)), word)
        for p in (1, 6, 15):
            self.assertEqual(impulse(p, 507, "python"), impulse(p, 507))

    def test_dense(self):
        word = (1, 1, 0)
        slots = [0]*(position(2)+1)
        for k, bit in enumerate(word):
            slots[position(k)] = bit
        qs = [q for bit in slots for q in SLOTS[bit]]
        d = 57*len(slots)
        self.assertEqual(tape(word.__getitem__, d), fast(qs, 0, 1)[-d:][::-1])

    def test_cones(self):
        for word in product(range(2), repeat=3):
            s = sum(word)
            for k, visit in enumerate(replay(word.__getitem__, 3, s)):
                self.assertEqual(visit.before, s)
                self.assertEqual(visit.command, word[k])
                s = MAPS[word[k]][s]
                self.assertEqual(visit.after, s)
        word = (0, 1, 1, 0)
        out = list(replay(word.__getitem__, len(word), advance=adaptive))
        self.assertEqual(tuple(v.command for v in out), word)
        self.assertEqual([v.tick for v in out], [0, 234, 1248, 6747])


if __name__ == "__main__":
    unittest.main()
