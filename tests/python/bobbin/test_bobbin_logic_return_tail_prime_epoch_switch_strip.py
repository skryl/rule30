"""Full-row replay, inverse and data-dependent control on the moving strip."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip as strip
from research.general.rule30.rule30 import words


class StripTest(TestCase):
    def test_canonical_words(self):
        delays, exits = set(), set()
        for word in words(11):
            if word.startswith("01"):
                continue
            jump, after = strip.tick(word)
            self.assertLessEqual(jump, 2)
            self.assertEqual(len(after) + 2 * jump, len(word) + 1)
            self.assertEqual(strip.back(after), word)
            self.assertEqual(strip.tick(strip.back(word))[1], word)
            if (word + "00").startswith("00"):
                delays.add(strip.check(word))
            if word.startswith("0010"):
                exits.add(strip.route(word))
        self.assertEqual(delays, {2, 4, 6, 8})
        self.assertEqual(exits, set(strip.PROGRAM))

    def test_programmed_exits(self):
        for v in words(5):
            for name, code in strip.PROGRAM.items():
                word = strip.load(code + v)
                for _ in range(3):
                    word = strip.tick(word)[1]
                self.assertEqual(strip.route(word), name)
                self.assertEqual(strip.check(word), 4)

    def test_all_payloads_and_ticks_distinct(self):
        visited = set()
        for v in words(5):
            word = strip.load(v)
            for t in range(32):
                self.assertNotIn(word, visited)
                self.assertEqual(strip.decode(word, t), (t, v))
                visited.add(word)
                word = strip.tick(word)[1]

    def test_regular_orbits(self):
        for code in strip.PROGRAM.values():
            _, pairs, final, counts = strip.replay(code + "0100110", 128)
            self.assertEqual(2 * pairs + len(final), len(strip.load(code + "0100110")) + 128)
            self.assertGreaterEqual(sum(counts.values()), 1)

    def test_unbounded_destructive_count(self):
        for n in (0, 1, 2, 7, 26, 64):
            for bit in (0, 1):
                _, delay, body = strip.count_replay(n, bit, "10100")
                self.assertEqual(delay, 8 if bit else 4)
                self.assertEqual(len(body), 6 + 4 * n)
