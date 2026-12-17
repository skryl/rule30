"""The third site is fresh, independent and causally used."""
from itertools import product
import unittest

from research.double_relay.reel_nand import double_relay_reel_nand as nand
from research.double_relay.reel_feed.double_relay_reel_feed import (KEY, PROGRAM, SITES, code, digits, prepare,
                                    read, replay, start, update, west)
from research.general.packets.relay import evolve

WORDS = tuple(f"{i:03b}" for i in range(8))


class Feed(unittest.TestCase):
    def test_literal(self):
        self.assertEqual(PROGRAM[0] ^ PROGRAM[1], 1 << 4)
        for h in (0, 1):
            self.assertEqual(int(prepare(h, "")[::-1], 2), PROGRAM[h])
        for s in WORDS:
            self.assertEqual(west(s), west(s+"1010")[-114:])
            rows = [start(w, s) for w in WORDS]
            self.assertEqual({i for i in range(-114, 11)
                              if len({r[i] for r in rows}) > 1}, {3, 4, 7})
            for w, r in zip(WORDS, rows):
                self.assertEqual(read(code(w)), w)
                self.assertEqual(tuple(r[k] for k in SITES.values()), digits(w))

    def test_local_tables(self):
        for h, word in product((0, 1), WORDS):
            z = update(word, h)
            mid = {"10": 6, "11": 11, "01": 3}[z[:2]]
            for u in range(64):
                x = PROGRAM[h] | (code(word) << 38) | (u << 46)
                self.assertEqual(evolve(x, 11) & ((1 << 30)-1), KEY[h] | (mid << 26))
                self.assertNotEqual(evolve(x, 12) >> 27 & 1, int(z[0]))
            for u in range(256):
                x = KEY[h] | (mid << 26) | (u << 30)
                self.assertEqual(evolve(x, 15) & 255, code(z))

    def test_unpacked(self):
        stream = "011001"
        for word in WORDS:
            v = replay(word, stream, right="0101")
            row = start(word, stream, "0101")
            rows = list(row.cone(-107, 8, 26*len(v)))
            for k, u in enumerate(v):
                i = 107-12*k
                r = rows[26*k]
                self.assertEqual(tuple(r[i+j] for j in SITES.values()), digits(u.actual))
                self.assertEqual(r[i-34], 1-int(stream[k]))
                self.assertEqual(r[i-34], u.wire)
                self.assertEqual(rows[26*k+12][i+1], u.contact)
                self.assertEqual(rows[26*k+26][i-8], int(stream[k]))
                self.assertEqual(rows[26*k+26][i-12:i-4],
                                 tuple(map(int, f"{code(u.result):08b}"[::-1])))

    def test_all_three_from_same_packet(self):
        s = "111101"
        for j in SITES:
            v = replay("111", s)
            g = replay("111", s, edits={0: j})
            self.assertEqual((v[0].contact, g[0].contact), (1, 0))
            self.assertEqual((v[0].result[0], g[0].result[0]), ("0", "1"))
            self.assertEqual(code(g[0].operand) ^ code(v[0].operand), 1 << SITES[j])

    def test_isolated_west_and_later_admission(self):
        for word, s in product(WORDS, ("0", "1", "10010", "1010101")):
            v = replay(word, s, right="11101")
            t = replay(word, s, right="11101", port=True)
            self.assertEqual(v[:-1], t[:-1])
            self.assertEqual(v[-1].operand, t[-1].operand)
            self.assertEqual(code(v[-1].result) ^ code(t[-1].result), 16)
            k = len(v)
            s += "001011"
            a = replay(word, s)
            b = replay(word, s, edits={k: "C"})
            self.assertEqual(a[:k], b[:k])
            self.assertEqual(b[k].operand, t[-1].result)
            self.assertEqual(a[k].result[2], b[k].result[2])
            self.assertNotEqual(a[k].result[1], b[k].result[1])
            self.assertEqual(a[k].result[0] != b[k].result[0], a[k].actual[1] == "1")

    def test_specialization(self):
        for w in WORDS:
            if w[2] == "0":
                continue
            stream = "1"*12
            self.assertEqual(west(stream), nand.west(len(stream)))
            self.assertEqual([v.result[:2] for v in replay(w, stream)],
                             [v.result for v in nand.replay(w[:2], len(stream))])

    def test_errors(self):
        for args in (("111", ""), ("11", "0"), ("011", "02")):
            with self.assertRaises(ValueError):
                replay(*args)
        with self.assertRaises(ValueError):
            replay("111", "01", edits={0: "D"})


if __name__ == "__main__":
    unittest.main()
