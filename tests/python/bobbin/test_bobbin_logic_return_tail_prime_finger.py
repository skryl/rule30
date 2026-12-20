from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger


class PrimeFingerTest(TestCase):
    def test_generator_certificates(self):
        for b, permutation in enumerate(finger.UPDATE):
            for i, j in enumerate(permutation):
                self.assertEqual(prime.route(finger.word(b), i), (j, 565))

    def test_symmetric(self):
        start = tuple(range(5))
        words = [start]
        seen = {start}
        for word in words:
            for command in finger.UPDATE:
                result = tuple(command[i] for i in word)
                if result not in seen:
                    seen.add(result)
                    words.append(result)
        self.assertEqual(len(seen), 120)

    def test_one_pin(self):
        zero, one = finger.BLOCKS
        self.assertEqual(len(one), finger.WIDTH)
        self.assertEqual(len(zero), finger.WIDTH)
        self.assertEqual(tuple(i for i in range(len(one)) if zero[i] != one[i]), (finger.PIN,))
        for j in range(4):
            left = finger.install("0000")
            right = finger.install("0"*j + "1" + "0"*(3-j))
            self.assertEqual(left.start, right.start)
            self.assertEqual(tuple(i for i, (a, b) in enumerate(zip(left.data[::-1], right.data[::-1]))
                                   if a != b), tuple(36 + j*finger.WIDTH + i for i in (finger.PIN,)))
            pin = 36 + j*finger.WIDTH + finger.PIN
            self.assertEqual(left.data[::-1][pin], "0")
            self.assertEqual(right.data[::-1][pin], "1")

    def test_ordinary_orbit(self):
        for word in ("", "00000", "01001"):
            states = [2]
            for b in word:
                states.append(finger.UPDATE[int(b)][states[-1]])
            _, observed, bit = finger.replay(word)
            self.assertEqual(observed, tuple(states))
            self.assertEqual(bit, int(states[-1] == 2))

    def test_validation(self):
        with self.assertRaises(ValueError):
            finger.install("02")
        with self.assertRaises(ValueError):
            finger.word(-1)
