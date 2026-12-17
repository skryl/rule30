from itertools import product
import unittest

from research.general.packets.relay import evolve, packed
from research.general.target_switch.target_switch import BLOCK, packet, replay, seed


class TargetSwitchTest(unittest.TestCase):
    def test_fixed_program(self):
        base = seed(0, 0, 30)
        self.assertTrue(base.data.endswith(seed(0, 0, 7).data))
        for u, v in product((0, 1), repeat=2):
            row = seed(u, v, 30)
            changes = [i for i in range(row.start, 6) if row[i] != base[i]]
            self.assertEqual(changes, [i for i, flag in ((0, u), (4, v)) if flag])
            state = packed(row.data)
            for j in reversed(range(30)):
                self.assertEqual((state >> (42*j)) & ((1 << 42)-1), BLOCK)
                state = evolve(state, 28)

    def test_all_writes(self):
        for u, v, a, b, c in product((0, 1), repeat=5):
            edits = {0: f"{a}{b}{c}"}
            events = list(replay(u, v, 26, edits))
            first = events[0]
            self.assertEqual((first.sent, first.received, first.read),
                             (1-v, (1-v)^a, u^v^a^b))
            bit = v^a^b^c
            self.assertEqual(first.output, packet(1-(u&bit), 1-((1-u)&bit)))
            if u:
                self.assertEqual(events[1].output, packet(bit, 1-bit))
            for event in events:
                self.assertEqual(event.preload, "111111")
            for event in events[1::3]:
                self.assertEqual(event.data, first.output)
                self.assertEqual(event.read, bit)

    def test_physical_sites(self):
        for v in (0, 1):
            row = seed(1, v, 11)
            steps = list(row.cone(-200, 5, 308))
            for m in range(4):
                t, i = 84*m, 200-42*m
                self.assertEqual(steps[t+31][i-11], v)
                self.assertEqual(steps[t+33][i-51:i-45], (1,)*6)
                self.assertEqual(steps[t+56][i-28:i-22], tuple(map(int, packet(v, 1-v))))

    def test_repeated_diagnostics(self):
        edits = {i: bits for i, bits in zip(range(1, 100, 4), ["100", "010", "001"]*9)}
        u = v = 1
        for k, event in enumerate(replay(u, v, 100, edits)):
            self.assertEqual(event.data, packet(u, v))
            self.assertEqual(event.preload, "111111")
            p = v ^ (k in edits)
            u, v = 1-(u&p), 1-((1-u)&p)
            self.assertEqual(event.output, packet(u, v))


if __name__ == "__main__":
    unittest.main()
