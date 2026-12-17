import unittest

from research.compass_bell.crest_tempo_field_tap import compass_bell_crest_tempo_field_tap as tap
from research.compass_queue.flare_focus.compass_queue_flare_focus import APPEND, layout
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program


class FieldTapTest(unittest.TestCase):
    def test_opposite_polarity(self):
        q = Program(("",))
        a = tap.replay(q, "1", 0, 0, backend="python")
        b = tap.replay(APPEND, "1", 0, 0, backend="python")
        self.assertEqual((a.polarity, b.polarity), (1, 0))
        self.assertEqual((a.first, b.first), (5331, 5331))

    def test_phase_bit(self):
        for p in (0, 1):
            self.assertEqual(tap.pad(p, False) ^ tap.pad(p, True), 1 << (8 if p else 10))

    def test_exchange(self):
        for program in (APPEND, Program(("",))):
            portraits = []
            for word, enabled in (("0", False), ("0", True), ("1", True)):
                g = layout(program, "0", word)
                row = tap.encode(g, enabled)
                _, (portrait,) = sample(row, [(6, 9, len(row.data)+6)], "python")
                portraits.append(int(portrait[::-1], 2))
            self.assertEqual(portraits[0] ^ portraits[1], 1 << (3292-9-(3 if g.polarity else 1)))
            self.assertEqual(portraits[1] ^ portraits[2], 1 << (3292-9))

    @unittest.skipUnless(EXE.is_file(), "needs fast orbit tool")
    def test_generation(self):
        a = tap.replay(APPEND, "1", 1, 1, diagnostic=True)
        b = tap.replay(APPEND, "1", 1, 2, diagnostic=True)
        self.assertEqual((a.launch, a.tape, a.raw_tap, a.first), (98, "1", 12860, 25813))
        self.assertEqual((b.launch, b.tape, b.raw_tap, b.first), (98, "1", 12860, None))

    @unittest.skipUnless(EXE.is_file(), "needs fast orbit tool")
    def test_inputs(self):
        for program, mark in ((APPEND, 1), (Program(("",)), 0)):
            for w in ("0", "00", "01"):
                a = tap.replay(program, w, 1, mark, diagnostic=True)
                self.assertEqual(a.first, 6585 if w == "01" else None)
