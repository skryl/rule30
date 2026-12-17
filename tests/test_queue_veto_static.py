from unittest import TestCase

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS


def probe(phase, seed, backend="auto"):
    wall = "".join(str(z >> phase & 1) for z in COLUMNS)
    x = Row(f"{seed:b}"[::-1], 1, wall)
    _, rows = sample(x, [(t, -32, 37) for t in range(111)], backend)
    hit = next((t for t, r in enumerate(rows) if r[32:34] == "01"), None)
    seen = next((t for t, r in enumerate(rows) if r[22:26] == "1000"), None)
    pair = next((t for t in range(1, len(rows))
                 if rows[t-1][25] == rows[t][25] == "0"), None)
    far = next((t for t, r in enumerate(rows) if r[:7] == "0101010"), None)
    return hit, seen, pair, far


class QueueVetoStatic(TestCase):
    def test_initial_contacts(self):
        for phase, lag in ((0, 12), (3, 22), (5, 20), (10, 15), (11, 14)):
            for seed in range(1, 32, 2):
                k = lag + 13 if phase == 10 and seed & 2 and seed & 12 else lag
                self.assertEqual(probe(phase, seed, "python"), (0, k, k, k+47))
                self.assertEqual((phase+k) % 13, 12)

    def test_delayed_contact(self):
        for backend in ("auto", "python"):
            self.assertEqual(probe(11, 0x27316, backend), (39, 53, 53, 100))
            self.assertEqual(probe(11, 0x27336, backend), (None, None, None, None))
