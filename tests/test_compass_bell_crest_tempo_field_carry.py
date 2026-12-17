import unittest
from itertools import product

from research.tempo.field_carry import compass_bell_crest_tempo_field_carry as carry
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.general.orbits.orbits import EXE


class CarryTests(unittest.TestCase):
    def test_empty(self):
        for a in (0, 1):
            r = carry.replay(a, [], backend="python")
            self.assertEqual(r.missing, 314 if a else None)

    @unittest.skipUnless(PIN.is_file(), "needs accelerated inverse")
    def test_one_cell(self):
        cards = [(14, 0), (8, 1)]
        u = carry.board(0, cards)
        v = carry.board(1, cards)
        self.assertEqual(u.data[:-1], v.data[:-1])
        self.assertNotEqual(u.data[-1], v.data[-1])
        self.assertEqual(len(u.data), 31425)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs fast tools")
    def test_gates(self):
        for g, b in product(range(16), range(2)):
            for a, e, f in product(range(2), repeat=3):
                r = carry.replay(a, [(g, b)], edit=(0, e, f), short=True)
                self.assertEqual(int(r.selectors[-1]), (g >> (2*(a ^ e)+(b ^ f))) & 1)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs fast tools")
    def test_continuation(self):
        cards = [(14, 1), (14, 0)]
        for edit, states, date, lost in [(None, "011", 2769, 61474),
                                         ((0, 0, 1), "000", 2771, None),
                                         ((1, 0, 1), "011", 2769, 61474),
                                         ((1, 1, 0), "010", 2769, None),
                                         ((1, 1, 1), "011", 2769, 61474)]:
            r = carry.replay(0, cards, edit=edit)
            self.assertEqual((r.selectors, r.launches[-1], r.missing), (states, date, lost))
