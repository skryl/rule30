import itertools
import random
import unittest

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, words
from research.track_flag.slate.track_flag_slate import (
    Buffer, DuoReader, Reader, address, enabled, log2, packet,
    query, ray_at, signal, span, ticket,
)
from research.track_flag.slate.track_flag_slate_replay import block, replay, square, window
from research.track_pair_read.overview.track_pair_read_serial import panel
from research.track_pair_read.single.track_pair_read_single import opening


class SlateTest(unittest.TestCase):
    def test_raw_packet(self):
        rng = random.Random(1927)
        for d in range(4):
            n = 1 << d
            rows = [[rng.randrange(8) for _ in range(n)] for _ in range(n)]
            x = sum(a << (3*(j*n+i)) for j, row in enumerate(rows)
                    for i, a in enumerate(row))
            rows.append([0]*n)
            for k in range(n*n):
                j, i = divmod(k, n)
                a = rows[j][i+1] if i+1 < n else 0
                expected = (rows[j][0] + 8*a + 64*rows[j+1][i] +
                            512*(i == 0) + 1024*(k == 0) + 2048*(k+1 == n*n))
                self.assertEqual(packet(d, x, k), expected)

    def test_broadcast(self):
        for n in (2, 4, 8):
            rows = ['1'*k for k in range(n)]
            start = block(rows)
            x = sum(body(w) << (3*n*k) for k, w in enumerate(rows))
            for i in range(16*n*n):
                self.assertEqual(ticket(start+i), (n, x, i))
                self.assertEqual(query(start+i), body(rows[0]))
                z = packet(log2(n), x, i//16)
                self.assertEqual(signal(start+i), z >> (15-i % 16) & 1)

    def test_receiver(self):
        # Every first row of length at most two, every second row of two
        # arbitrary octal digits, and no reset of the receiver between blocks.
        for rules in (("",), ("0", "11"), ("1",), ("110", "0")):
            p = Program(rules)
            buf = Buffer(p)
            for word in words(2):
                qs = [w for _, w in p.states(word, 2)]
                qs.extend([""]*(3-len(qs)))
                for y in range(64):
                    e = block([word, ""])+(y << 12)
                    hits = [i for i in range(64) if buf.push(signal(e+i))]
                    expected = [63] if y == body(qs[1]) and qs[2] == "" else []
                    self.assertEqual(hits, expected)
                    self.assertEqual((buf.index, buf.value), (0, 0))
                    self.assertLessEqual(buf.offset, buf.limit)

    def test_moves(self):
        for solo in (True, False):
            for e in (0, 1, (1 << 26)-1, 1 << 26,
                      (1 << 64)-1, 1 << 64, (1 << 256)-1, 1 << 256):
                b = 5
                m = span(e, solo)
                expected = 2*(span(e+1, solo)-m)
                self.assertEqual(expected, 12 if solo else 8)
                dates = list(range(-6, 2)) + list(range(m-1, m+24))
                pauses = [j for j in dates if
                          ray_at(b, e, j, solo) < ray_at(b, e, j-1, solo)]
                self.assertEqual(len(pauses), expected)
                self.assertEqual(-3 in pauses, enabled(b, e))
                self.assertEqual(ray_at(b, e, m+24, solo), ray_at(b, e+1, -7, solo))
                self.assertTrue(all(ray_at(b, e, j-1, solo)-ray_at(b, e, j, solo)
                                    in (0, 1) for j in dates))

    def test_absolute(self):
        # Use an artificial unit strobe to fit a fully enabled timestamp.
        for solo in (True, False):
            e = 1 << 16
            self.assertTrue(enabled(0, e))
            t = (3 << (16*(e+1)))-query(e)-1
            m = span(e, solo)
            for j in (-4, -3, 0, m+1, m+2, m+6, m+24):
                self.assertEqual(address(0, t+j, solo)-(t+j), ray_at(0, e, j, solo))
            with self.assertRaises(ValueError):
                address(0, -1, solo)

    def test_ordinary_ticks(self):
        p = Program(("0",))
        q = panel(p)
        for cls in (Reader, DuoReader):
            b = log2(q.P)
            solo = cls is Reader
            _, trace = sample(encode(p, "1"), [(t, address(b, t, solo),
                                                1 if solo else 2) for t in range(512)])
            r = cls(p)
            for x in trace:
                self.assertFalse(r.read(int(x[::-1], 2)))
            self.assertEqual(r.buffer.index, 0)

    def test_reduced_blocks(self):
        for p, word, n, stop in ((Program(("000",)), "0", 2, True),
                                 (Program(("000",)), "1", 4, True),
                                 (Program(("000",)), "10", 4, False),
                                 (Program(("001",)), "1", 4, False)):
            start = square(p, word, n)
            for solo in (False, True):
                run = replay(p, word, start, solo)
                self.assertEqual(run.data, tuple(signal(start+i) for i in range(16*n*n)))
                e = start+16*n*n-1
                self.assertEqual(run.reports, ((e, span(e, solo)+(6 if solo else 2)),)
                                 if stop else ())
                tampered = replay(p, word, block([word]+["1"]*(n-1)), solo)
                self.assertFalse(tampered.reports)
        p = Program(("000",))
        with self.assertRaises(ValueError):
            replay(p, "", square(p, "1", 2))

    def test_header_boundaries(self):
        # The initial three blank bits precede the seven common seed bits.
        for b, c in itertools.product(range(4), repeat=2):
            row = "0001010010"
            for east in (b, c):
                carry = east
                old = ""
                for digit in reversed(row):
                    bit = int(digit) ^ bool(carry)
                    old = str(bit) + old
                    carry = (2*carry+bit) & 3
                row = old + str(east & 1) + str(east >> 1)
            self.assertEqual(row[0], "1")

    def test_opening_and_front(self):
        for suffix in itertools.product("01", repeat=2):
            p = Program(("00"+"".join(suffix),))
            q = panel(p)
            for n in (2, 4, 16):
                start = square(p, "", n)
                for e in (start, start+5, start+15):
                    head, length, tail = window(q, e)
                    self.assertEqual("".join(map(str, head)), opening(q.header, -2-2*length))
                    self.assertEqual(head, (0, 0, 1, 0))
                    self.assertEqual(tail[:4], (0, 1, 0, 0))
                    self.assertEqual(tail[-1], signal(e))
