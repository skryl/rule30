from itertools import product
from math import isqrt
from unittest import TestCase

from research.two_feedback.five.two_feedback_five import MAPS, PACKETS
from research.two_reach.first.two_reach_first import dense
from research.two_reach.monitor.two_reach_monitor import BLOCK, WIDE, MOVES, answer, slot


class MonitorTest(TestCase):
    def test_sparse_common_interfaces(self):
        # Only square-numbered dates have a key. States are unbounded
        # in between. Input 3 coalesces with trajectory 1 after setup.
        def phase(x, t):
            return ((x[0] if x[0] < 3 else 1)+t) % 3

        def key(x, t):
            return phase(x, t) if t >= x[1] and isqrt(t)**2 == t else None

        def signal(x, t):
            return (t == x[2] and t < x[1]) or (t >= x[1] and t % 3 == 1 and phase(x, t) == 0)

        basis = ((0, 0, -1), (1, 0, -1))
        for state, cutoff, early in product(range(4), range(11), (-1, 1)):
            x = state, cutoff, early
            yes, t = answer(signal, key, basis, x)
            self.assertEqual(yes, state == 2 or 0 <= early < cutoff)
            if not yes:
                self.assertEqual(isqrt(t)**2, t)
                self.assertGreaterEqual(t, cutoff)

    def test_guard_and_extended_transitions(self):
        tails = (0, 1, (1 << 80)-1, 0x899A68C9150F3941)
        for bit in (0, 1):
            self.assertEqual(int(dense((bit,)).data[:-8][::-1], 2), BLOCK[bit])
            for width, states, moves in ((8, PACKETS, MAPS), (11, WIDE, MOVES)):
                for i, word in enumerate(states):
                    cases = [slot(bit, word, z, width) for z in tails]
                    self.assertTrue(all(record == cases[0] for record in cases))
                    self.assertEqual(cases[0][1], states[moves[bit][i]])
        for b in (0, 1):
            self.assertEqual(slot(b, WIDE[2])[1], slot(b, WIDE[5])[1])
            self.assertEqual(slot(b, WIDE[4])[1] >> 10, 1-b)

    def test_formation_and_recalled_command(self):
        # The first low is a real gate. No reset or packet replacement.
        for initial, bits in product(range(5), product((0, 1), repeat=6)):
            stream = (0,)+bits
            row = dense(stream, initial)
            z = int(row.data[::-1], 2)
            state = initial
            for j, b in enumerate(stream, 1):
                for _ in range(39):
                    z ^= (z >> 1) | (z >> 2)
                state = MAPS[b][state]
                if j >= 2:
                    expected = WIDE[5 if state == 2 and b else state]
                    self.assertEqual((z >> (57*(len(stream)-j))) & 2047, expected)

    def test_one_slot_sharpness(self):
        for width in (8, 11):
            z = BLOCK[0] | (26 << 57)
            y = z ^ (1 << (57+width))
            for _ in range(2):
                z ^= (z >> 1) | (z >> 2)
                y ^= (y >> 1) | (y >> 2)
            self.assertEqual(((z ^ y) >> (57+width-4)) & 1, 1)
