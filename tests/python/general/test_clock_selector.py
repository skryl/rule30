"""Independent gate replays, certificate generation and a complete detector run."""

from itertools import product
import os
from pathlib import Path
import random
import re
import unittest

from research.general.clock_selector import certificates, clock_selector as cs


RULES = Path(__file__).resolve().parents[3] / "Rule30"


def tick(word, width):
    # Ordinary truth table in order 000, 001, ..., 111.
    return sum(((30 >> (((word >> i & 1) << 2) | (word >> i & 2)
                         | (word >> (i+2) & 1))) & 1) << i for i in range(width))


def advance(x, ticks):
    for _ in range(ticks):
        x = cs.step(x)
    return x


class SelectorTest(unittest.TestCase):
    def test_tables(self):
        data = (RULES / "ClockSelectorData.lean").read_text()
        self.assertEqual(int(re.search(r"def seed : Nat := (0x\w+)", data)[1], 16), cs.CLOCK)
        for phase, x in enumerate(cs.RECEIVER):
            self.assertEqual(x & 1, phase % 2)
            self.assertNotEqual(x & 3, 0)
            self.assertEqual(((x ^ cs.RECEIVER[(phase+34) % 68]) >> 163) & 1, 1)
            self.assertEqual(tick(x | cs.pair(phase) << 392, 392), cs.RECEIVER[(phase+1) % 68])
        for s, b in product((False, True), repeat=2):
            key = f"| {str(s).lower()}, {str(b).lower()} => "
            expected = data.split(key)[1].splitlines()[0]
            self.assertEqual(certificates.recipe(s, b), int(expected, 16))

    def test_cut_schedule(self):
        source = (RULES / "ClockAlarmDistance.lean").read_text()
        cuts = source.split("def cut (i : Nat) := [")[1].split("]")[0]
        self.assertEqual(certificates.cuts(), list(map(int, cuts.split(","))))
        for i, d in enumerate(certificates.cuts()):
            self.assertLessEqual(d, 10*i+2)

    def test_inverse(self):
        rng = random.Random(457)
        for n in (1, 6, 7, 8, 10, 16, 456, 462):
            for drive in (cs.PORTS, cs.checker(1), cs.checker(0)):
                x = y = rng.getrandbits(n)
                for t in range(23):
                    y = tick(y | (drive[t % len(drive)] << n), n)
                self.assertEqual(cs.rewind(y, n, drive, 23), x)
        # A westward extension does not change any common site.
        for t in (0, 7, 57, 312):
            self.assertEqual(cs.wall(t, 49) >> 42, cs.wall(t, 7))

    def test_switch(self):
        for w in ("", "0", "1", "-", "-110-", "1-10"):
            for bit, stored, target in product(range(2), repeat=3):
                score, state = cs.measure(w, bit)
                base = sum(954 if a == "-" else 2969 for a in w)
                delay = 1 ^ state ^ bit ^ (score & 1)
                t = 699 + 26*state + base + 34*score + 307
                x = cs.switch(w, bit, stored, target, high=0x52DA)
                result = (advance(x, t) >> 2) & 1
                self.assertEqual(result, target ^ (stored if state else delay))

    def test_controlled_pair(self):
        for bit, k, d, a in product(range(2), repeat=4):
            w = f"{k}{k}{d}"
            score, _ = cs.measure(w, bit)
            t = 699 + 26*bit + 3*2969 + 34*score + 307
            y = advance(cs.switch(w, bit, a, 0), t)
            self.assertEqual((y >> 2) & 1, a if bit else d)
            self.assertEqual((y >> 1) & 1, k if bit else int(k == d))
            self.assertEqual((cs.step(y) ^ y) & 1, k | a if bit else (1-k) | d)

    def test_threshold(self):
        for w in ("", "0", "10-", "101", "--01--", "0111001"):
            for bit in range(2):
                score, _ = cs.measure(w, bit)
                for k in {0, score}:
                    blocks, date = cs.layout(w, k)
                    self.assertEqual((date+313) % 12, 0)
                    x, width, phase = cs.pulse(blocks, bit)
                    y, _, _ = cs.pulse(blocks, 1-bit)
                    self.assertEqual(x ^ y, 1 << (width+957))
                    clock = cs.RECEIVER[(phase + 34*((phase+date) % 68 < 34)) % 68]
                    bridge = cs.rewind(21, 6, cs.checker(phase), date+306)
                    start = x << 398 | clock << 6 | bridge
                    self.assertEqual(advance(start, date+313) & 15, 8+(score == k))

    @unittest.skipUnless(os.getenv("CLOCK_SELECTOR_FULL"), "complete detector replay")
    def test_detector(self):
        a, b = (cs.encode("1", 0, bit, after=16) for bit in range(2))
        self.assertEqual((a.pin, a.handoff, a.deadline), (99185, 8052, 217716))
        self.assertEqual(a.word ^ b.word, 1 << (a.pin-a.left))
        self.assertEqual(cs.replay(a), ((9,), ()))
        self.assertEqual(cs.replay(b), ((8,), (a.deadline,)))
        self.assertEqual(cs.replay(a, edit=0), ((8,), (a.deadline,)))


if __name__ == "__main__":
    unittest.main()
