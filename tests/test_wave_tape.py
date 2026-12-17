from itertools import product
import unittest

from research.general.packets.relay import evolve, packed
from research.general.wave_tape.wave_tape import COMMANDS, LEFT, WIDTH, _round, prefix, records, replay, seed, stream, window

PAIRS = tuple(product((0, 1), repeat=2))


def dispatch(first, second):
    a, d = first
    c, e = second
    if d:
        return a, 1-a
    if a:
        return 1 ^ (c & e), 1
    return 1, c | (1-e)


class WaveTapeTest(unittest.TestCase):
    def test_all_inputs_and_diagnostics(self):
        for uv, p in product(PAIRS, repeat=2):
            u, v = uv
            a, b = p
            loads = (p, (1, 1), (0, 1))
            row = window(uv, loads, 100)
            n = -row.start-WIDTH
            tail = packed(prefix(loads[1:], n))
            for flags in product((0, 1), repeat=5):
                l, h, m, low, high = flags
                if m and not u:
                    continue
                bits = "".join(map(str, flags))
                state, e = _round(packed(row.data), 0, -row.start, bits)
                self.assertEqual(state & ((1 << n)-1), tail)
                self.assertEqual(e.preload, p)
                a1, d = (1-a) ^ l, b ^ u ^ h
                self.assertEqual(e.first, (a1, d))
                if u:
                    self.assertEqual(e.control, v ^ m)
                self.assertEqual(e.second, (a1 ^ d ^ low, d ^ (u & v) ^ m ^ high))
                self.assertEqual(e.output, dispatch(e.first, e.second))

    def test_fixed_phase(self):
        for n in range(5):
            data = PAIRS[:n]
            r = seed((1, 0), data)
            self.assertEqual(r.start, -294*n)
            self.assertEqual(r.left, LEFT)
            self.assertEqual(r.right, "0")
            self.assertTrue(r.data.endswith(window((1, 0), data).data))
            for i in range(r.start-70, r.start):
                self.assertEqual(r[i], (0x2197 >> (i % 14)) & 1)
            x = packed(r.data)
            length = -r.start
            for j, p in enumerate(data):
                self.assertEqual((x >> (length-WIDTH)) & ((1 << WIDTH)-1), COMMANDS[p])
                x = evolve(x, 50)
                length -= WIDTH
                self.assertEqual(x & ((1 << length)-1),
                                 packed(prefix(data[j+1:], length)))

    def test_selected_phase(self):
        for v, a in PAIRS:
            for p in PAIRS:
                data = ((a, 1), p)
                normal, later = replay((1, v), data)
                self.assertEqual(normal.first, (1-a, 0))
                self.assertEqual(normal.second, (1-a, v))
                for mask in ("00100", "00001"):
                    first, other = replay((1, v), data, {0: mask})
                    self.assertEqual(first.first, normal.first)
                    self.assertEqual(first.second, (1-a, 1-v))
                    self.assertEqual(later.preload, other.preload)
                    self.assertEqual(later.first[1] ^ other.first[1], 1-a)
                    self.assertEqual(later.second[1] ^ other.second[1], a)

    def test_record_word(self):
        data = PAIRS + ((0, 1), (1, 0))
        loads = records(data)
        for initial in (0, 1):
            for edit in (False, True):
                v = initial
                events = list(replay((1, v), loads, {0: "00001"} if edit else None))
                for k, (a, b) in enumerate(data):
                    first, other = events[7*k:7*k+2]
                    self.assertEqual(first.data, (1, v))
                    self.assertEqual(first.first, (1-a, 0))
                    if k == 0 and edit:
                        v ^= 1
                    self.assertEqual(first.second, (1-a, v))
                    self.assertEqual(other.first[1], (1-a) & v)
                    self.assertEqual(other.second[1], 1 ^ (a & v))
                    v ^= b
                    self.assertEqual(events[7*k+6].output, (1, v))

    def test_repeated_and_scalar_orbit(self):
        for v in (0, 1):
            for i, (e, f) in enumerate(zip(stream(v, 15), stream(v, 15, {0: "00001"}))):
                self.assertEqual(e.first, (0, 0))
                self.assertEqual(f.first, e.first)
                self.assertEqual(e.second[1], v ^ (i % 2))
                self.assertNotEqual(e.second, f.second)
        row = window((1, 0), PAIRS)
        cone = list(row.cone(-130, 5, 200))
        for e in replay((1, 0), PAIRS):
            t, i = e.tick, 130+e.site
            for dt, dx, digit in (
                (0, 0, e.data), (0, -34, e.preload), (15, -19, e.first),
                (23, -11, e.second), (50, -30, e.output)
            ):
                self.assertEqual((cone[t+dt][i+dx], cone[t+dt][i+dx+4]), digit)
            self.assertEqual(cone[t+18][i-4], e.control)


if __name__ == "__main__":
    unittest.main()
