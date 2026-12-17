from collections import deque
from itertools import product
from unittest import TestCase

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.cross.forward_loom_bobbin_cross import FLIP, PACKETS, address, install, query, replay, term
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send
from research.forward_loom_bobbin.switch.forward_loom_bobbin_switch import install as single

PAIRS = ("00", "01", "10", "11")


class TestCross(TestCase):
    def test_shared_decoder(self):
        for side, digit, matched in product((0, 1), (2, 3), (0, 1)):
            code = PACKETS[side][digit-2]
            self.assertLessEqual(len(code), 71)
            self.assertLessEqual(set(code), set("012"))
            residual = tuple(map(int, code))
            tail = (0, 1, 2, 3) if matched else (2, 2, 2, 2)
            for cursor in (1, 0, 0, *tail):
                write, residual = send(cursor, residual)
                self.assertEqual(write, cursor)
            self.assertEqual(residual, (digit,) if side == matched else ())

    def test_crossed_terms(self):
        for pair in PAIRS:
            residual = tuple(map(int, term(pair, 0)))
            for cursor in (1, 2):
                write, residual = send(cursor, residual)
                self.assertEqual(write, cursor)
            self.assertEqual(residual, (4, 2, 3, 3, 3) if pair == "01" else (3,)*5)

    def test_every_truth_table(self):
        for n in (0, 1, 4):
            dates = set()
            for g, bits in product(range(16), PAIRS):
                row = query(g, bits)
                trace = replay(n, "10000", "", row)
                dates.add(tuple(r[:2] for r in trace.rows))
                result = g >> (int(bits, 2) ^ (3 if n % 2 else 0)) & 1
                self.assertEqual(trace.queue, "" if result else "10000")
                for m, reading in enumerate(trace.rows):
                    self.assertEqual(reading.row, query(g, bits.translate(FLIP) if m % 2 else bits))
            self.assertEqual(len(dates), 1)

    def test_address(self):
        bits = "001011100"
        for n in (0, 1, 3, 6):
            dates = set()
            for i, value in enumerate(bits):
                trace = replay(n, "", "111", address(n, bits, i))
                dates.add(tuple(r[:2] for r in trace.rows))
                self.assertEqual(trace.rows[-1].row[::2], "1"*i+"0"+"1"*(len(bits)-i-1))
                target = "111" if int(value) ^ (n % 2) else ""
                self.assertEqual(trace.queue, "".join(TABLE[:len(target)]))
            self.assertEqual(len(dates), 1)
        base = install(3, "", "111", address(3, bits, 0))
        longer = install(3, "", "111", address(3, bits+"0", 0))
        self.assertEqual(len(longer)-len(base), 50)

    def test_each_raw_head(self):
        for i in range(5):
            row = address(3, "00101", i)
            trace = replay(3, "10000", "", row)
            q = deque(install(3, "10000", "", row))
            expected = {}
            for _, start, data in trace.rows:
                for k, bit in enumerate(data):
                    t = start+50*(k//2)+5*(k % 2)
                    expected[t] = bit
                    expected[t+25] = bit.translate(FLIP)
            for t in range(trace.tick):
                if t in expected:
                    self.assertEqual(t % 5, 2)
                    self.assertEqual(q[0], expected[t])
                if q.popleft() == "1":
                    q.extend(TABLE[t % 5])
            self.assertEqual("".join(q), trace.queue)

    def test_direct_nesting_cost(self):
        words = ["", "00", "10000", "00100", "000111"]
        for x, y in product(words, repeat=2):
            a = single(2, x, y, 0)
            b = install(3, x, y, "00")
            for tape in (a, b):
                highs = len(scan(0, tape).ones)
                self.assertGreaterEqual(highs, 49*(x+y).count("1")+2)
        first = single(1, "1", "", 0)
        second = install(1, first, "", "00")
        self.assertGreaterEqual(24*second.count("1")+1, 49**2*(24+1))

    def test_empty_and_invalid(self):
        self.assertEqual(replay(2, "1", "", "").queue, "10000")
        with self.assertRaises(ValueError):
            query(16, "11")
        with self.assertRaises(ValueError):
            query(2, "101")
        with self.assertRaises(ValueError):
            address(3, "101", 3)
        with self.assertRaises(ValueError):
            replay(1, "", "", "1010")
        with self.assertRaises(ValueError):
            replay(1, "", "", "1")
