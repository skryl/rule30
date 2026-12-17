"""Check the four-site ring against individual Rule 30 cells and cones."""
from itertools import product
from random import Random
import unittest

from research.double_relay.reel_four.double_relay_reel_four import (CODES, COMMAND, STRUCK, WEST, code, pack,
                                    read, replay, start, update)
from research.general.packets.relay import evolve

WORDS = tuple(f"{i:04b}" for i in range(16))


class Four(unittest.TestCase):
    def test_table(self):
        self.assertEqual((len(WEST), int(WEST[-1:]+WEST[:-1], 2)), (14, 3011))
        self.assertEqual({pack(w) for w in WORDS}, set(WORDS))
        for w, tail in product(WORDS, range(4)):
            x = COMMAND | (code(w) << 8) | (tail << 24)
            self.assertEqual(pack(w), f"{code(w):016b}"[:4][::-1])
            self.assertEqual(read(code(w)), w)
            self.assertEqual(evolve(x, 5) & 65535, code(update(w)))
            if w in STRUCK:
                self.assertEqual(evolve(evolve(x, 1) ^ (1 << 20), 4) & 65535,
                                 code(STRUCK[w]))
        for pos, j, polarity in product(range(16), range(4), (0, 1)):
            self.assertNotEqual(tuple((x >> pos & 1) ^ polarity for x in CODES),
                                tuple(int(update(w)[j]) for w in WORDS))

    def test_direct_cones(self):
        for w in WORDS:
            trace = replay(w, 12, right="1101110")
            cone = list(start(w, "1101110").cone(-45, 15, 60))
            expected = w
            for k, v in enumerate(trace):
                i = 45-3*k
                row = cone[5*k]
                after = cone[5*k+1]
                bits = (row[i+15], 1-after[i+13], after[i+14], 1-row[i+14])
                self.assertEqual("".join(map(str, bits)), expected)
                self.assertEqual((v.tick, v.origin, v.actual), (5*k, -3*k, expected))
                self.assertEqual(row[i-8:i], tuple(map(int, f"{COMMAND:08b}"[::-1])))
                self.assertEqual(row[i:i+16], tuple(map(int, f"{code(expected):016b}"[::-1])))
                expected = update(expected)
                self.assertEqual(v.result, expected)
            self.assertEqual(cone[60][9:25], tuple(map(int, f"{code(expected):016b}"[::-1])))

    def test_whole_substitution(self):
        for a, b in product(WORDS, repeat=2):
            t = replay(a, 20, replace={7: b})
            self.assertEqual(t[7].operand, b)
            self.assertEqual([v.result for v in t[7:]], [v.result for v in replay(b, 13)])

    def test_canonical_phase_flip(self):
        for word in set(STRUCK)-{"0000"}:
            ordinary = replay(word, 20)
            for k in (0, 7, 18):
                other = replay(word, 20, flip=[k])
                self.assertEqual(ordinary[:k], other[:k])
                self.assertEqual((code(word) ^ code(update(word))).bit_count(), 1)
                self.assertEqual(other[k].operand, update(ordinary[k].operand))
                for a, b in zip(ordinary[k:], other[k:]):
                    self.assertEqual(b.result, update(a.result))

    def test_paired_schedule(self):
        gen = Random(175)
        for word in WORDS:
            for k in (2, 13, 40):
                later = {j for j in range(k+1, 70) if gen.getrandbits(1)}
                t = replay(word, 70, pulse=later, right="00110")
                v = replay(word, 70, pulse=later | {k}, right="00110")
                self.assertEqual(t[:k], v[:k])
                self.assertEqual(t[k].actual, v[k].actual)
                for a, b in zip(t[k:], v[k:]):
                    self.assertNotEqual(a.result[3], b.result[3])

    def test_raw_edit_replay(self):
        # The reference here evolves unpacked cells, including each edit
        # at tick 5k+1 before the next four ticks.
        pulses = {2, 4, 5, 11}
        visits = replay("0001", 15, right="101", pulse=pulses)
        board = start("0001", "101")
        row = [board[i] for i in range(-125, 50)]
        for t in range(75):
            k = t // 5
            i = 125-t-3*k
            if t % 5 == 0:
                self.assertEqual(row[i:i+16], list(map(int, f"{visits[k].packet:016b}"[::-1])))
            if t % 5 == 1 and k in pulses:
                self.assertNotEqual(row[i+13], int(visits[k].actual[1]))
                row[i+13] ^= 1
            row = [a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:])]
        self.assertEqual(row[5:21], list(map(int, f"{code(visits[-1].result):016b}"[::-1])))

    def test_external_schedule(self):
        for word in STRUCK:
            gen = Random(code(word))
            u = [1-int(word[3])] + [gen.getrandbits(1) for _ in range(99)]
            band = int(word in {"1011", "1110"})
            pulses = [k for k, (a, b) in enumerate(zip(u, u[1:])) if a ^ b ^ band]
            visits = replay(word, 100, pulse=pulses)
            self.assertEqual([v.packet >> 14 & 1 for v in visits], u)

    def test_invalid(self):
        for word in ("011", "0210"):
            with self.assertRaises(ValueError):
                code(word)
        for kwargs in ({"pulse": [0]}, {"flip": [0]}, {"pulse": [3], "flip": [3]},
                       {"replace": {8: "1101"}}):
            with self.assertRaises(ValueError):
                replay("0001", 8, **kwargs)


if __name__ == "__main__":
    unittest.main()
