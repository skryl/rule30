import unittest

from research.coupler.causal.coupler_projection import advance, column, predecessors, rejected, signatures, stationary


def brute(states, width, p, offset):
    """Direct Boolean neighborhood evaluation including the eastern free bit."""
    center = column(offset, p)
    right = column(offset+1, p)
    outputs = set()
    for z in states:
        if not center and z % 2 != right:
            continue
        for u in (0, 1):
            cells = [center]+[z >> i & 1 for i in range(width)]+[u]
            bits = [(cells[i] ^ (cells[i+1] | cells[i+2])) for i in range(width)]
            outputs.add(sum(b << i for i, b in enumerate(bits)))
    return outputs


class TestProjection(unittest.TestCase):
    def test_lift_matches_full_graph(self):
        for offset, start in ((0, 11), (3, 2), (40, 2)):
            for k, lifted in enumerate(stationary(7, start, offset), 1):
                states = set(range(1 << k))
                while True:
                    after = states
                    for p in range(start, start+13):
                        after = brute(after, k, p, offset)
                    if states == after:
                        break
                    states = after
                self.assertEqual(lifted, states)

    def test_inverse(self):
        for p in range(13):
            for old in range(32):
                observed = advance({old}, p, 5)
                self.assertEqual(observed, brute({old}, 5, p, 0))
                for z in observed:
                    parents = {v % 32 for v in predecessors(z, p, 5)}
                    self.assertIn(old, parents)

    def test_ancestry(self):
        self.assertIsNone(rejected(2, 9, 7, 16, 9))
        self.assertEqual(rejected(2, 9, 7, 16, 10), 10)
        self.assertEqual(rejected(2, 9, 7, 16, 17), 10)
        self.assertIsNone(rejected(0x16, 11, 5, 16, 8))

    def test_projected_first_hits(self):
        states = list(stationary(16))[-1]
        words = signatures(states, 12)
        self.assertEqual((len(states), len(words)), (1036, 63))
        self.assertIn(0xADB, words)
