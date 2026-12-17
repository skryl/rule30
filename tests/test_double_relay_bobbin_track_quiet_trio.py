import unittest

from research.double_relay_bobbin_track.quiet_trio.double_relay_bobbin_track_quiet_trio import across, layout, read, verify
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import track
from research.general.rule30.rule30 import words


class TrioTest(unittest.TestCase):
    rules = track("00100").program.rules

    def test_every_anti_sequence(self):
        for mask in range(1 << 16):
            both = mask | ((65535-mask) << 16)
            f = lambda i: (both >> (i % 32)) & 1
            t = across(f)
            self.assertEqual((f(t), f(t+2), f(t+4), f(t+16)), (0, 1, 1, 1))
            self.assertTrue(f(t+8) or f(t+1))

    def test_both_middle_rays(self):
        self.assertEqual(layout(2), ((5, 1), (8, 0), (12, 704)))
        self.assertEqual(layout(6), ((9, 3), (15, 16), (16, 128)))
        for k in (2, 6):
            for i in range(10):
                tape = "0"*(k+i)+"1"+"0"*(15-i)
                probes = read(tape, self.rules, k, literal=(k == 2))
                flags = tuple(p.high for p in probes)
                self.assertTrue(any(flags))
                self.assertEqual(flags[0], i < 3)
                if i > 2:
                    self.assertTrue(flags[1] if i in (3, 4, 5 if k == 2 else 8)
                                    else flags[2])

    def test_exhaustion(self):
        # Fresh phase-four launch of the actual last Y0, tail length twelve.
        fixture = self.rules[4]
        self.assertEqual(fixture, "001000000000")
        early = read(fixture, self.rules, 2, start=4, literal=True)
        end = read(fixture, self.rules, 6, start=4, literal=True)
        self.assertEqual(tuple(p.high for p in early), (True, False, True))
        self.assertEqual(tuple((p.tick, p.site) for p in end),
                         ((524661, 524635), (1050613, 1050573), (1589237, 1589195)))
        self.assertFalse(any(p.high for p in end))

    def test_early_track(self):
        for payload in ("1", "00100"):
            for word in words(3):
                for k in (2, 6):
                    verify(payload, word, k)
        for word in ("0", "1", ""):
            direct = verify("00100", word, 2, literal=True)
            self.assertEqual(direct, verify("00100", word, 2))

    def test_dropped_slots(self):
        clean = verify("00100", "0", 2, literal=True)
        skipped = verify("00100", "0", 2, misses=(1, 2, 4),
                         lost=lambda i: 1, literal=True)
        self.assertEqual(tuple(p.high for p in clean), tuple(p.high for p in skipped))
        self.assertEqual(tuple((y.tick-x.tick) >> 15 for x, y in zip(clean, skipped)),
                         (3, 5, 9))
        self.assertEqual(skipped, verify("00100", "0", 2, misses=(1, 2, 4),
                                       lost=lambda i: 1))
        delayed = verify("00100", "0", 2, misses=(10**20, 2, 5))
        self.assertEqual(tuple(p.high for p in delayed), tuple(p.high for p in clean))

    def test_bad_indices(self):
        with self.assertRaises(ValueError):
            verify("1", "1", 3)
        with self.assertRaises(ValueError):
            verify("", "1", 2)
        with self.assertRaises(ValueError):
            read("", self.rules, 2, misses=(1, -1, 2))
        with self.assertRaises(ValueError):
            read("", self.rules, 2, lost=lambda i: -1)


if __name__ == "__main__":
    unittest.main()
