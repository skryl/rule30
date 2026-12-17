from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.watch_head.sieve.watch_head_sieve import ALLOWED, BASE, GUARD, RAW, number
from research.watch_head.sentry.watch_head_sentry import tick
from research.watch_head.sieve_driven.watch_head_sieve_driven import HEAD, Record, SPACER, install, replay


class Driven(TestCase):
    def test_installation(self):
        self.assertEqual(HEAD, 55)
        for word, top in (("", 0xa113), ("0", 0xa175), ("1", 0xa1d8)):
            x = install(word)
            self.assertEqual((x.start, len(x.data)), (1, 61))
            self.assertEqual(number(x.data), BASE | SPACER << 26 | top << 45)
        with self.assertRaises(ValueError):
            install("10")
        with self.assertRaises(ValueError):
            replay("", True)

    def test_second_contact(self):
        for trail in range(32):
            x = 0x44aba3fa | trail << 31
            for j in range(16, 20):
                self.assertEqual(x >> 21 & 31 == number(RAW), j in (16, 18))
                self.assertNotEqual(x >> 6 & ((1 << 27) - 1), number(GUARD))
                x = tick(x, 958 >> (j % 10) & 1)
            self.assertEqual(x % (1 << 26), BASE)
            self.assertIn(x >> 26 & 31, ALLOWED)

    @skipUnless(EXE.is_file(), "native replay")
    def test_ordinary(self):
        self.assertEqual(replay("")[1],
                         Record("", False, (16,), 1964, 1, 65, 12, None, 2390))
        self.assertEqual(replay("0")[1],
                         Record("0", False, (16,), 944, 1, 15, 32, None, 1260))
        self.assertEqual(replay("1")[1],
                         Record("1", False, (16, 2756), 3024, 0, 1, 12, 3036, None))

    @skipUnless(EXE.is_file(), "native replay")
    def test_sender(self):
        self.assertEqual(replay("1", True, "scalar")[1],
                         Record("1", True, (16,), 3984, 1, 15, 12, None, 4180))

    @skipUnless(EXE.is_file(), "native replay")
    def test_individual_pin_changes(self):
        for tape, when, expected in (("", 1964, 1976), ("0", 944, 976), ("1", 3024, None)):
            _, rows = sample(install(tape), [(t, 7, 27) for t in range(3500)],
                             "scalar", flip=(when, 33))
            self.assertEqual(next((t for t, x in enumerate(rows) if x == GUARD), None),
                             expected)
