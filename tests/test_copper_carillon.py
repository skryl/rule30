from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.copper.carillon.copper_carillon import CLEAR, FIRST, HOT, SECOND, WORDS, replay_prefix, slots, step, table
from research.general.orbits.orbits import EXE


def advance(state, i, b):
    return int(table(i, b)[WORDS.index(step(WORDS[state]))])


class TestCarillon(TestCase):
    def test_groups(self):
        for s, bits in product(range(4), product(range(2), repeat=9)):
            results = []
            current = s
            for i, b in enumerate(bits):
                current = advance(current, i, b)
                results.append(current)
            expected = FIRST if bits[0] else SECOND if s == FIRST and bits[2] else CLEAR
            self.assertEqual(results[7], expected)
            hits = [i for i in range(8) if results[i:i+2] == [HOT, HOT]]
            self.assertEqual(hits, [4] if s == SECOND and not bits[0] and bits[4] else [])

    def test_guards(self):
        for p in product(range(2), repeat=5):
            bits = list(slots(80))
            for i, b in zip((0, 8, 10, 16, 20), p):
                bits[i] = b
            results = [CLEAR]
            for i, b in enumerate(bits):
                results.append(advance(results[-1], i, b))
            self.assertEqual([i for i in range(79) if results[i+1:i+3] == [HOT, HOT]],
                             [20, 60] if p == (1, 0, 1, 0, 1) else [60])

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_native(self):
        trace, reports = replay_prefix(slots(22))
        self.assertEqual(reports, (266503,))
        self.assertEqual([trace.triples[i+1] for i in (0, 10, 20)], [WORDS[HOT]] * 3)
