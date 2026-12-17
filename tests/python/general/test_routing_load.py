import unittest

from research.general.routing.routing import TRIPLE
from research.general.routing_load.routing_load import prepare, replay


class TestRoutingLoad(unittest.TestCase):
    def test_raw_bits(self):
        for program in ("", "001", "11000101"):
            initial = prepare(program, 0)
            for u in range(8):
                actual = prepare(program, u)
                expected = list(initial)
                for i, value in zip((0, 2, 3), format(u, "03b")):
                    expected[-10 + i] = value
                self.assertEqual(actual, "".join(expected))

    def test_all_permutations(self):
        for perm, code in TRIPLE.programs().items():
            for u in range(8):
                events = list(replay(code, u))
                v = u ^ int(u < 2)
                self.assertEqual(events[0], (8, -5, TRIPLE.words[v], v))
                self.assertEqual(events[-1][-1], int(perm[v]))
