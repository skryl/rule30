from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity import merge as m
from research.general.orbits.orbits import EXE


class MergeTest(TestCase):
    def test_open_ends(self):
        for c in "LH":
            for b, state in product(range(2), range(5)):
                self.assertEqual(m.prime.route(m.tiles(c, b), state),
                                 (m.TABLE[c][b][state], m.TICKS[c]//12))

    def test_only_positive_pins(self):
        for c in m.TABLE:
            low, high = (m.field(c, b) for b in (0, 1))
            self.assertEqual(len(low), {"L": 7350, "H": 11914}.get(c, 9586))
            diff = [(i, x, y) for i, (x, y) in enumerate(zip(low, high, strict=True)) if x != y]
            self.assertEqual(diff, [(m.PINS[c], "0", "1")] if c in m.PINS else [])

    def test_all_transitions_independently(self):
        for side in (0, 1):
            for g, macro in zip(m.GENERATORS, m.LIBRARY[side], strict=True):
                self.assertEqual(m.action(macro, side), g)
                self.assertEqual(m.action(macro, 1-side), m.ID)
            cat = m.catalog(side)
            self.assertEqual(len(cat), 3125)
            for f in product(range(5), repeat=5):
                self.assertEqual(m.action(cat[f], side), f)
                self.assertEqual(m.action(cat[f], 1-side), m.ID)

    def test_boundaries(self):
        self.assertEqual(m.compile_pair(m.ID, m.ID), "")
        self.assertRaises(ValueError, m.compile_pair, m.ID, (3, 2, 1, 0, 5))
        self.assertRaises(ValueError, m.install, [(1, "H")], [0])
        self.assertRaises(ValueError, m.tiles, "A", 0)
        self.assertRaises(ValueError, m.tiles, "H", 2)

    @skipUnless(EXE.is_file(), "build orbit_fast to check physical markers")
    def test_raw(self):
        for pair in [(g, m.ID) for g in m.GENERATORS] + [(m.ID, g) for g in m.GENERATORS]:
            word = m.compile_pair(*pair)
            for bit in range(2):
                _, t, _, states, answer = m.replay([(0, word)], [bit])
                self.assertEqual(states[-1], pair[bit][2])
                self.assertEqual(t, 12+m.duration(word))
                self.assertEqual(answer, int(pair[bit][2] == 2))

    @skipUnless(EXE.is_file(), "build orbit_fast to check physical markers")
    def test_two_inputs(self):
        f, g = m.GENERATORS[0], m.GENERATORS[2]
        first = m.compile_pair(f, g)
        second = m.compile_pair(m.ID, f)
        for a, b in product(range(2), repeat=2):
            _, _, _, states, _ = m.replay([(0, first), (1, second)], [a, b])
            self.assertEqual(states[-1], (m.ID, f)[b][(f, g)[a][2]])
