"""Independent single-cell replays for autonomous NAND and copy."""
from itertools import product
from random import Random
import unittest

from research.double_relay.reel_nand.double_relay_reel_nand import (MERGE, RESTORE, WEST, code, pair, prepare, read,
                                   replay, start, update, west)
from research.general.packets.relay import evolve

WORDS = ("00", "01", "10", "11")


class Nand(unittest.TestCase):
    def test_compilation_and_independence(self):
        target = ""
        for n in range(1, 12):
            target = prepare(target)
            self.assertEqual(west(n), target)
            self.assertEqual(int(target[-38:][::-1], 2), WEST)
        for launch in (False, True):
            boards = [start(w, 7, launch=launch, right="101") for w in WORDS]
            places = {i for i in range(-285, 60) if len({x[i] for x in boards}) > 1}
            self.assertEqual(places, {3, 6 if launch else 7})
            for x, w in zip(boards, WORDS):
                self.assertEqual((x[3], x[6 if launch else 7]), pair(w))

    def test_tables(self):
        for w in WORDS:
            self.assertEqual(read(code(w)), w)
            a, b = pair(w)
            m = 3+8*(1-b) if a else 6
            for u in range(64):
                x = MERGE | code(w) << 12 | u << 20
                self.assertEqual(evolve(x, 11) & 15, m)
            for u, v in product(range(256), range(2)):
                x = v | RESTORE << 1 | m << 27 | u << 31
                z = evolve(x, 1)
                self.assertEqual(z >> 28 & 1, a & b)
                plain = evolve(z, 14)
                altered = evolve(z ^ (1 << 28), 14)
                self.assertEqual((plain >> 1) & 255, code(update(w)))
                self.assertEqual((plain ^ altered) & 511, a << 4)

    def test_unpacked_cone(self):
        for w, launch in product(WORDS, (False, True)):
            visits = replay(w, 5, launch=launch, right="11010")
            board = start(w, 5, launch=launch, right="11010")
            rows = list(board.cone(-93, 8, 136))
            for v in visits:
                i, t = 93+v.origin, v.tick
                self.assertEqual(rows[t][i:i+8], tuple(map(int, f"{code(v.actual):08b}"[::-1])))
                self.assertEqual((rows[t][i+3], rows[t][i+7]), pair(v.actual))
                self.assertEqual(rows[t+11][i-1:i+3], tuple(map(int, f"{v.middle:04b}"[::-1])))
                self.assertEqual(rows[t+12][i+1], v.conjunction)
                self.assertEqual((rows[t+26][i-9], rows[t+26][i-5]), pair(v.result))
            if launch:
                a, b = pair(w)
                self.assertEqual(pair(visits[0].actual), (1-a, 1-b))
                self.assertEqual(pair(visits[0].result), (a | b, 1-a))

    def test_interventions_and_persistence(self):
        for w, k, mask in product(WORDS, range(5), ("01", "10", "11")):
            v = replay(w, 12)
            u = replay(w, 12, edits={k: mask})
            self.assertEqual(u[:k], v[:k])
            self.assertEqual(code(u[k].operand) ^ code(v[k].actual), code(mask) ^ 51)
            self.assertEqual(u[k].result, update(u[k].operand))
            a, b = pair(v[k].actual)
            if mask != "11":
                self.assertEqual(v[k].result[0] != u[k].result[0], bool(b if mask == "10" else a))
                self.assertEqual(v[k].result[1] != u[k].result[1], mask == "10")
                for left, right in zip(v[k:], u[k:]):
                    self.assertEqual(left.result != right.result, mask == "10" or bool(a))

    def test_contact(self):
        for w in WORDS:
            v = replay(w, 24)
            for k in (0, 2, 7, 11):
                u = replay(w, 24, touch=[k])
                self.assertEqual(v[:k], u[:k])
                self.assertEqual(v[k].actual, u[k].actual)
                self.assertEqual(v[k].result[0] != u[k].result[0], v[k].actual[0] == "1")
                self.assertEqual(v[k].result[1], u[k].result[1])
                self.assertEqual([r.result for r in u[k+1:]],
                                 [r.result for r in replay(u[k].result, 23-k)])

    def test_edited_unpacked_cells(self):
        edits = {0: "01", 1: "10", 3: "11"}
        touch = {1, 2, 4}
        visits = replay("11", 5, launch=True, edits=edits, touch=touch, right="0101")
        board = start("11", 5, launch=True, right="0101")
        row = [board[j] for j in range(-200, 80)]
        for t in range(136):
            k, e = divmod(t-6, 26)
            i = 200-t-4-12*k
            if e == 0:
                v = visits[k]
                self.assertEqual((row[i+3], row[i+7]), pair(v.actual))
                a, b = pair(edits.get(k, "00"))
                row[i+3] ^= a
                row[i+7] ^= b
            if e == 12 and k in touch:
                row[i+1] ^= 1
            row = [a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:])]
        self.assertEqual((row[3], row[7]), pair(visits[-1].result))

    def test_long_and_repeated(self):
        gen = Random(771637)
        edits = {j: gen.choice(WORDS) for j in range(0, 113, 6)}
        touch = set(range(5, 113, 7))
        for w in WORDS:
            v = replay(w, 113, edits=edits, touch=touch, right="1")
            self.assertEqual([u.result for u in v[:-1]], [u.actual for u in v[1:]])
            stock = replay(w, 18)
            for j in range(1, 16):
                self.assertIn("11", [r.actual for r in stock[j:j+3]])

    def test_reject_invalid(self):
        with self.assertRaises(ValueError):
            replay("111", 3)
        with self.assertRaises(ValueError):
            replay("11", 0)
        with self.assertRaises(ValueError):
            replay("01", 3, touch=[3])
        with self.assertRaises(ValueError):
            replay("01", 3, edits={2: "X0"})


if __name__ == "__main__":
    unittest.main()
