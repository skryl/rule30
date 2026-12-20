from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_switch as switch


class PrimeSwitchTest(TestCase):
    def test_generator_certificates(self):
        for b, permutation in enumerate(switch.UPDATE):
            for i, j in enumerate(permutation):
                self.assertEqual(prime.route(switch.word(b), i), (j, 786))

    def test_symmetric(self):
        start = tuple(range(5))
        words = [start]
        seen = {start}
        for word in words:
            for command in switch.UPDATE:
                result = tuple(command[i] for i in word)
                if result not in seen:
                    seen.add(result)
                    words.append(result)
        self.assertEqual(len(seen), 120)

    def test_two_pins(self):
        zero, one = switch.BLOCKS
        self.assertEqual(len(one), switch.WIDTH)
        self.assertEqual(len(zero), switch.WIDTH)
        self.assertEqual(tuple(i for i in range(len(one)) if zero[i] != one[i]), switch.PINS)
        for j in range(4):
            left = switch.install("0000")
            right = switch.install("0"*j + "1" + "0"*(3-j))
            self.assertEqual(left.start, right.start)
            self.assertEqual(tuple(i for i, (a, b) in enumerate(zip(left.data[::-1], right.data[::-1]))
                                   if a != b), tuple(36 + j*switch.WIDTH + i for i in switch.PINS))
            for i, b in zip(switch.PINS, "10"):
                self.assertEqual(right.data[::-1][36 + j*switch.WIDTH + i], b)

    def test_ordinary_orbit(self):
        for word in ("", "01010", "00110"):
            states = [2]
            for b in word:
                states.append(switch.UPDATE[int(b)][states[-1]])
            _, observed, bit = switch.replay(word)
            self.assertEqual(observed, tuple(states))
            self.assertEqual(bit, int(states[-1] == 2))

    def test_validation(self):
        with self.assertRaises(ValueError):
            switch.install("02")
        with self.assertRaises(ValueError):
            switch.word(-1)
