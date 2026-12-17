from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.moving_reel.chain.moving_reel_chain import encoded
from research.moving_reel.loop.moving_reel_loop import COMMAND, profile, replay, successor
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve


class MovingReelLoop(TestCase):
    def test_completion(self):
        for digits in product(range(2), repeat=3):
            a, b, c = digits
            for mode, q in enumerate(COMMAND):
                if mode and (c if b else a):
                    continue
                output = successor(*digits, mode)
                for tail in range(64):
                    seed = q | (int(encoded(*digits)[::-1], 2) << 22) | (tail << 25)
                    self.assertEqual(_evolve(seed, 14) & 7, int(encoded(*output)[::-1], 2))

    def test_period(self):
        self.assertEqual(len(profile()[1]), 9346)
        _, states, answer = replay("000", "0"*128, "python")
        self.assertEqual(answer, "0111"*32)
        self.assertEqual(states[:5], ("000", "110", "001", "010", "000"))

    def test_replace(self):
        for i in range(8):
            digits = f"{i:03b}"
            _, states, _ = replay("000", "0"*10, "python", assign=digits)
            self.assertEqual(states[1:], replay(digits, "0"*10, "python")[1][1:])

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_generated(self):
        mode, states, answers = replay("10101", "01001111")
        self.assertNotEqual(mode, "python")
        self.assertEqual(states[:4], ("111", "110", "000", "110"))
        self.assertEqual(answers, "01011111")
