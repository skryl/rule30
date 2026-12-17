from itertools import product
import unittest

from research.general.packets.relay import evolve, packed
from research.general.routed_tape.routed_tape import PERIOD, decode, ground, prefix, replay, seed, update, window
from research.general.target_switch.target_switch import packet

PAIRS = tuple(product((0, 1), repeat=2))


class RoutedTapeTest(unittest.TestCase):
    def test_all_pairs(self):
        for s in PAIRS:
            for data in product(PAIRS, repeat=3):
                history = []
                t = s
                for p, event in zip(data, replay(*s, data)):
                    self.assertEqual(event.preload, packet(*p))
                    self.assertEqual(event.data, packet(*t))
                    t = update(t, p)
                    history.append(t)
                    self.assertEqual(event.output, packet(*t))
                    self.assertEqual(update(s, update(s, p)), p)
                self.assertEqual(tuple(decode(s, history)), data)

    def test_fixed_phase_and_terminal(self):
        rows = []
        for n in range(5):
            data = PAIRS[:n]
            x = seed(1, 0, data)
            rows.append(x)
            self.assertEqual(x.start, -206-PERIOD*n)
            self.assertEqual(x.left, rows[0].left)
            self.assertEqual(x.right, "0")
            expected = ground(-x.start+60)[:60]
            self.assertEqual(x.left[:60][::-1], expected)
            self.assertTrue(x.data.endswith(window(1, 0, data, 160).data))
            state = packed(x.data)
            length = -x.start
            for j in range(n):
                state = evolve(state, 28)
                length -= 42
                self.assertEqual(state & ((1 << length)-1),
                                 packed(prefix(data[j+1:], length)))
            for _ in range(8):
                u, v = ((state >> k) & 1 for k in (length, length+4))
                state = evolve(state, 14)
                length -= 21
                self.assertEqual((state >> length) & 63, packed(packet(1, u & (1-v))))
                self.assertEqual(state & ((1 << length)-1), packed(ground(length)))

    def test_interventions_and_arbitrary_link(self):
        bits = tuple((i.bit_count() % 2, 1) for i in range(20))
        for s in PAIRS:
            normal = list(replay(*s, bits))
            for d, e, f in product((0, 1), repeat=3):
                flags = f"{d}{e}{f}"
                changed = list(replay(*s, bits, {0: flags}))
                for p, r in zip(normal, changed):
                    self.assertEqual(p.preload, r.preload)
                    self.assertEqual(p.output != r.output, bool(d ^ e ^ f))
        for v, a, b, d, e, f, g in product((0, 1), repeat=7):
            events = list(replay(1, v, ((a, 1), (b, 1)), {0: f"{d}{e}{f}{g}"}))
            z = a ^ v ^ d ^ e ^ f ^ g
            self.assertEqual(events[1].read, 1-z)
            self.assertEqual(events[1].preload, packet(b, 1))
            self.assertEqual(events[1].output, packet(b ^ z, z))

    def test_physical_sites(self):
        data = PAIRS + PAIRS[::-1]
        x = window(1, 1, data)
        rows = list(x.cone(-168, 5, len(data)*28+3))
        for k, event in enumerate(replay(1, 1, data)):
            i, t = 168-14*k, 28*k
            self.assertEqual(rows[t+5][i-37:i-31], tuple(map(int, event.preload)))
            self.assertEqual(rows[t+28][i-14:i-8], tuple(map(int, event.output)))
            u, v = int(event.output[0]), int(event.output[4])
            self.assertEqual(rows[t+31][i-11], u ^ v)


if __name__ == "__main__":
    unittest.main()
