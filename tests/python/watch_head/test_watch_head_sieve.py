from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.watch_head.sentry.watch_head_sentry import CORE, VALID, board, tick
from research.watch_head.sieve.watch_head_sieve import (
    ALLOWED, BASE, GUARD, LINE, RAW, Record, frontier, number, replay, safe,
)


class Sieve(TestCase):
    def test_frontier(self):
        states = list(frontier())
        self.assertTrue(states[-1] <= states[0])
        self.assertTrue({2 + 4 * i % 32 for i in VALID} <= ALLOWED)
        for t, frame in enumerate(states[:20]):
            self.assertEqual(len({x % (1 << 26) for x in frame}), 1)
            for x in frame:
                self.assertEqual(x >> 25 & 1, LINE >> t & 1)
                self.assertNotEqual(x >> 21 & 31, number(RAW))
                if t % 10 in (0, 6):
                    self.assertEqual(x & 1, 0)
                for b in (0, 1):
                    y = tick(x | (b << 31), 958 >> (t % 10) & 1)
                    self.assertEqual(y >> 21 & 31 == number(RAW),
                                     t == 15 and bool(x >> 26 & 1))

    def test_safe(self):
        states = list(safe())
        self.assertTrue(states[-1] <= states[0])
        self.assertEqual((number(GUARD), GUARD[15:20]), (0x12ae8f, RAW))
        for t, frame in enumerate(states[:-1]):
            for x in frame:
                self.assertNotEqual(x >> 6, number(GUARD[:7]))
                if t % 10 in (0, 6):
                    self.assertEqual(x & 1, 0)

    def test_prefixes(self):
        for bits, key, delay, size, expected in (
                (29, 0x6b456d9, 40, 32, CORE + (6 << 28)),
                (24, 0xfb16d9, 36, 33, 0x4aba3fa),
                (19, 0x19fd9, 36, 33, 0x104aba3fa)):
            n, x = bits + 28, CORE + (key << 28)
            self.assertEqual(x % (1 << 26), BASE)
            for t in range(delay):
                self.assertNotEqual(x >> 21 & 31, number(RAW))
                n -= 1 - (x >> (n - 1))
                x = tick(x, 958 >> (t % 10) & 1) % (1 << n)
            self.assertGreaterEqual(n, size)
            self.assertEqual(x % (1 << size), expected)

    @skipUnless(EXE.is_file(), "long native replays")
    def test_continuous(self):
        self.assertEqual(replay(0)[1],
                         Record(0, None, 22159, None, 22173, 22176, 65, None, 22630))
        self.assertEqual(replay(1)[1],
                         Record(1, None, 17239, 17260, 24659, 24676, 1, 24676, None))

    @skipUnless(EXE.is_file(), "long native replays")
    def test_scalar(self):
        zero, one = [sample(board(v).row, [(t, -155, 189)], "scalar")[1][0]
                     for v, t in ((0, 22176), (1, 24676))]
        self.assertEqual(zero[:-1], one[:-1])
        self.assertEqual((zero[-27:], one[-27:]), (GUARD[:-1] + "1", GUARD))

    @skipUnless(EXE.is_file(), "long native replays")
    def test_diagnostics(self):
        self.assertEqual(replay(1, "sender")[1],
                         Record(1, "sender", 21819, None, 21823, 21836, 15, None, 22450))
        self.assertEqual(replay(0, "pin")[1],
                         Record(0, "pin", 17239, None, 17253, 17256, 1, 17256, None))
        self.assertEqual(replay(1, "pin")[1],
                         Record(1, "pin", 19359, None, 19363, 19376, 15, None, 19820))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(1, "clock")
        with self.assertRaises(ValueError):
            replay(0, "sender")
