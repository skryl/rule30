import unittest

from research.double_relay_bobbin_track.quiet_anchor.double_relay_bobbin_track_quiet_anchor import SMALL, trace, verify
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track


class AnchorTest(unittest.TestCase):
    def test_conditional_span_and_lock(self):
        for word, opening, period in (("0", 16, 524288), ("1", 12, 32768)):
            first, second, third = verify(word, 3)
            self.assertFalse(first.high)
            self.assertEqual(len(first.commands), opening)
            self.assertTrue(second.high and third.high)
            self.assertEqual((second.k, third.k), (opening, opening))
            self.assertEqual((second.commands, third.commands), ((), ()))
            self.assertEqual((third.tick-second.tick, third.site-second.site),
                             (period, period))
            ticks = [first.tick] + [x.tick for x in first.commands] + [second.tick]
            self.assertTrue(all(x < y for x, y in zip(ticks, ticks[1:])))

    def test_generated_letter(self):
        rules = list(SMALL)
        rules[2] = encode("1")
        first, second = trace("0", 2, rules=rules, last_commands=0)
        self.assertEqual(first.commands[0].written, "00100000")
        self.assertEqual(first.commands[10].written, encode("1"))
        self.assertEqual(second.k, 16)
        self.assertFalse(second.high)

    def test_command_diagnostic(self):
        rules = track("00100").program.rules
        for word in ("0", "1"):
            normal = next(trace(word, 1, rules=rules, last_commands=2))
            flipped = next(trace(word, 1, rules=rules, flip=0, last_commands=2))
            self.assertEqual((normal.tick, normal.site), (1, -4))
            self.assertFalse(normal.high)
            self.assertTrue(flipped.high)
            self.assertEqual(normal.commands[0], flipped.commands[0])
            a, b = normal.commands[1], flipped.commands[1]
            self.assertEqual((a.tick, a.site), (b.tick, b.site))
            self.assertNotEqual(a.high, b.high)
            self.assertEqual({a.written, b.written}, {"", rules[1]})

    def test_lock_cancellation(self):
        expected = verify("1", 4)
        actual = list(trace("1", 4, flip=1))
        self.assertEqual(expected[0], actual[0])
        for q, u in zip(expected[1:], actual[1:]):
            self.assertEqual((q.tick, q.site, q.commands), (u.tick, u.site, u.commands))
            self.assertTrue(q.high)
            self.assertFalse(u.high)

    def test_skipped_and_empty(self):
        results = verify("1", 3, loss=lambda j: j+1)
        self.assertEqual([q.high for q in results], [False, True, True])
        self.assertEqual(results[2].tick-results[1].tick, 4*32768)
        start = verify("", 5)
        self.assertTrue(all(q.high and not q.commands for q in start))
        self.assertEqual([q.tick for q in start], [1, 9, 17, 25, 33])
        with self.assertRaises(ValueError):
            verify("", 1, loss=lambda j: -1)


if __name__ == "__main__":
    unittest.main()
