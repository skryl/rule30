from itertools import product
import unittest

from research.general.packets.relay import packed
from research.general.rewritten_tape.rewritten_tape import PERIOD, _round, encode, prefix, replay, seed, window
from research.general.target_switch.target_switch import packet

PAIRS = tuple(product((0, 1), repeat=2))


class RewrittenTapeTest(unittest.TestCase):
    def test_all_initial_words(self):
        for initial in (0, 1):
            for data in product(PAIRS, repeat=3):
                v = initial
                first = []
                for (a, b), e in zip(data, replay(initial, data)):
                    d = b ^ v
                    c = a ^ d
                    first.append((a, d))
                    self.assertEqual(e.data, packet(0, v))
                    self.assertEqual(e.preload, packet(a, b))
                    self.assertEqual(e.first, packet(a, d))
                    self.assertEqual(e.second, packet(c, d))
                    v = 1 ^ (c & d)
                    self.assertEqual(e.output, packet(0, v))
                self.assertEqual(tuple(encode(initial, first)), data)

    def test_seven_diagnostics_and_restoration(self):
        for v, a, b in product((0, 1), repeat=3):
            data = ((a, b), (0, 1), (0, 0))
            row = window(v, data, 160)
            remaining = -row.start-105
            target = packed(prefix(data[1:], remaining))
            for bits in product((0, 1), repeat=7):
                flags = ''.join(map(str, bits))
                f, g, h, low, high, again, copy = bits
                after, e = _round(packed(row.data), 0, -row.start, flags)
                self.assertEqual(after & ((1 << remaining)-1), target)
                self.assertEqual((e.sent, e.received, e.read), (1-v, 1-v ^ f, v ^ f ^ g))
                self.assertEqual(e.preload, packet(a, b))
                d = b ^ v ^ f ^ g ^ h ^ high
                c = a ^ low ^ d ^ again
                self.assertEqual(e.first, packet(a ^ low, d))
                self.assertEqual(e.second, packet(c, d ^ copy))
                answer = 1 ^ (c & d)
                self.assertEqual(e.output, packet(0, answer))
                _, next_event, last = replay(v, data, {0: flags})
                self.assertEqual(next_event.read, answer)
                self.assertEqual(next_event.first, packet(0, 1 ^ answer))
                self.assertEqual(last.data, e.output)

    def test_fixed_phase(self):
        first = seed(1, ())
        for data in (PAIRS[:1], PAIRS[:2], PAIRS[:3]):
            row = seed(0, data)
            self.assertEqual(row.start, -206-PERIOD*len(data))
            self.assertEqual(row.left, first.left)
            self.assertEqual(row.right, "0")
            self.assertTrue(row.data.endswith(window(0, data, 300).data))
            x = packed(row.data)
            n = -row.start
            for k in range(len(data)):
                x, _ = _round(x, k, n, "0111011")
                n -= 105
                self.assertEqual(x & ((1 << n)-1), packed(prefix(data[k+1:], n)))

    def test_direct_scalar_orbit(self):
        data = PAIRS + PAIRS[::-1]
        row = window(0, data)
        rows = list(row.cone(-300, 5, len(data)*70))
        for event in replay(0, data):
            t = event.tick
            i = 300+event.site
            for dt, dx, packet_bits in (
                (0, 0, event.data), (27, -32, event.preload), (35, -24, event.first),
                (43, -16, event.second), (70, -35, event.output)
            ):
                actual = rows[t+dt][i+dx:i+dx+6]
                self.assertEqual(actual, tuple(map(int, packet_bits)))


if __name__ == "__main__":
    unittest.main()
