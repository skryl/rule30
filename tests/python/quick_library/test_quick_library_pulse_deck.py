import random
import unittest
from itertools import product

from research.quick_library.pulse_deck import quick_library_pulse_deck as deck


PAIRS = ("00", "01", "10", "11")


class PulseDeck(unittest.TestCase):
    def test_each_extension(self):
        deck.validate()

    def test_all_paths_and_separate_replacements(self):
        for a, pair in product((0, 1), PAIRS):
            _, pick, value, reports = deck.read(a, pair, "", "01", diagnostic=True)
            s, u = int(pair[a]), int(pair[1-a])
            self.assertEqual((pick, value), ((1-u) & s, (1-u) & s))
            self.assertEqual(reports, [312] if u else [520] if s else [])

    def test_each_card_pair(self):
        rng = random.Random(104)
        for pair in product(deck.CODES, repeat=2):
            for a in (0, 1):
                deck.replay(pair, deck.load(a, rng.getrandbits(120)))

    def test_test_data_and_final_choice(self):
        for checks in ("11111", "11011"):
            for last in PAIRS:
                _, pick, value, reports = deck.read(0, "10", checks, last)
                self.assertEqual(pick, int("0" not in checks))
                self.assertEqual(value, int(last[pick]))
                self.assertEqual(reports, [1040] if value else [])

    def test_address_changes_only_register(self):
        program = deck.plan("10", "11", "10")
        x, y = [deck.row(program, deck.load(a, deck.START_MEMORY)) for a in (0, 1)]
        self.assertEqual(x.start, y.start)
        self.assertEqual(x.data[:-29], y.data[:-29])
        self.assertEqual(x.data[-16:], y.data[-16:])
        self.assertNotEqual(x[2], y[2])

    def test_remote_data_and_background(self):
        n = 13
        w = deck.load(0, deck.START_MEMORY)
        rows = [deck.row(deck.plan("10", "1"*n, pair), w) for pair in PAIRS]
        first = rows[0]
        for x in rows:
            self.assertEqual((x.left, x.right, x.start), ("10", "0", -624*(n+6)))
            cut = -104*(n+4) - x.start
            self.assertEqual(x.data[cut:], first.data[cut:])
        self.assertEqual(len({x.data for x in rows}), 4)
        for last in ("00", "01"):
            _, _, _, hits = deck.read(0, "10", "1"*n, last)
            self.assertEqual(hits, [] if last == "00" else [104*(n+5)])

    def test_empty_and_python_backend(self):
        self.assertEqual(deck.replay([], deck.load(0, 0))[1], [])
        self.assertEqual(deck.replay(["probe"], deck.load(1, 123), backend="python")[1], [0])
        self.assertEqual(deck.read(1, "10", "", "10", backend="python")[3], [312, 520])

    def test_arguments(self):
        for x in (-1, 0, 7):
            with self.assertRaises(ValueError):
                deck.register(x)
        for x in (("03", "1", "00"), ("11", "1x", "00"), ("11", "", "probe")):
            with self.assertRaises(ValueError):
                deck.plan(*x)
        with self.assertRaises(ValueError):
            deck.replay(["unknown"], deck.load(0, 0))
        with self.assertRaises(ValueError):
            deck.load(2, 0)


if __name__ == "__main__":
    unittest.main()
