import unittest

from research.compass_bell.crest_tempo_field_bell.compass_bell_crest_tempo_field_bell import load, replay
from research.general.orbits.orbits import EXE


class FieldBellTest(unittest.TestCase):
    def test_west(self):
        a, b = load("", 3), load("110101", 3)
        self.assertEqual(a.data+"110101", b.data)
        self.assertEqual((a.start, a.left, a.right), (-29510, "01", "0"))
        self.assertEqual(len(a.data), 30636)

    def test_pair(self):
        a = replay("", 2, "python", diagnostic=True)
        b = replay("0000001", 2, "python", diagnostic=True)
        self.assertEqual((a.controls, a.first), ("10", None))
        self.assertEqual((b.controls, b.first), ("11", 6769))

    @unittest.skipUnless(EXE.is_file(), "needs fast orbit tool")
    def test_effect(self):
        for word in ("", "1100101", "0000001", "1010101"):
            for k in (3, 5, 9):
                r = replay(word, k, diagnostic=True)
                self.assertNotEqual(*r.influence)
                self.assertEqual(r.first, r.date if r.controls[-1] == "1" else None)

    @unittest.skipUnless(EXE.is_file(), "needs fast orbit tool")
    def test_long(self):
        a = replay("", 50)
        b = replay("0000001", 50)
        self.assertEqual((a.first, b.first), (36529, None))
