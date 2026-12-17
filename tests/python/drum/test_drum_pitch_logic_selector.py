import unittest
from itertools import product

from research.drum.pitch_logic.drum_pitch_logic import IDENTITY, NAND
from research.drum.pitch_logic_selector.drum_pitch_logic_selector import Slot, assisted, pitch_slot, replay
from research.general.orbits.orbits import EXE
from research.penta.pitch.penta_pitch import Pitch
from research.penta.triad.penta_triad import TRANSFER, visit


class SelectorTests(unittest.TestCase):
    def test_every_query(self):
        # Test rejections as well as matching queries. No mask in the reader.
        for flag, state in product((False, True), range(4)):
            slot = Slot(flag, (None, False, True, None), IDENTITY)
            _, trace, reports, sends = replay([slot], state)
            self.assertEqual(trace, (state, state))
            self.assertEqual(reports, str(int(flag and state == 2))+"0"*9)
            self.assertEqual(sends, ("0001000000" if state == 2 else
                                     "0000100000" if state == 3 else "0"*10))

    def test_feedback(self):
        slot = Slot(True, (True, False), NAND)
        _, trace, reports, sends = replay([slot]*3, 1, right="10101")
        self.assertEqual(trace, (1, 3, 1, 3))
        self.assertEqual(reports, "0"*24)
        self.assertEqual(sends, "0"*10+"1"+"0"*13)

    def test_no_data(self):
        short = Slot(True, (), NAND)
        self.assertEqual(replay([short], 2)[1:], ((2, 2), "100000", "000000"))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar(self):
        slots = [Slot(True, (True, False, None), NAND), Slot(False, (), IDENTITY)]
        self.assertEqual(replay(slots, 3, "scalar")[1:], replay(slots, 3)[1:])

    def test_pitch_addresses(self):
        # Symbolic address check only. The raw tests use shorter programs.
        m = Pitch(TRANSFER)
        for token in m.tokens:
            slot = pitch_slot(m, token)
            self.assertEqual(6+len(slot.queries), m.D)
            positions = [(i, r) for i, r in enumerate(slot.queries, 2) if r is not None]
            self.assertEqual([i for i, _ in positions], m.mask[token])
            for q in (False, True):
                carry, children, report = visit(m.p, q, token)
                self.assertEqual(slot.update[2+q], carry)
                self.assertEqual(slot.report and not q, report)
                self.assertEqual(tuple(m.label[i % m.R] for i, r in positions if r == q),
                                 tuple(t for t in children if t is not None))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_unconditional_return(self):
        slot = Slot(True, (False, True), (0, 1, 1, 0))
        # Group 2 of slot zero returns at slot 1+2, now under phase one.
        # Its new high at group 3 returns at slot 1+8*3+3.
        result = assisted([slot]*5, (1,))
        self.assertEqual([a.incoming for a in result], [1, 0, 0, 1, 0])
        self.assertEqual([a.phase for a in result], [0, 1, 1, 1, 0])
        self.assertEqual(result[0].sends, "00100000")
        self.assertEqual(result[3].sends, "00010000")
        self.assertEqual(result[3].reports, "00000000")
        quiet = assisted([slot]*5, (0,))
        self.assertFalse(any("1" in a.sends+a.reports for a in quiet))

    def test_line_requirements(self):
        slot = Slot(False, (), (0, 1, 0, 1))
        with self.assertRaises(ValueError):
            assisted([slot], ())
        with self.assertRaises(ValueError):
            assisted([Slot(True, (), NAND)], (1,))
        with self.assertRaises(ValueError):
            assisted([slot, Slot(True, (None,), slot.update)], (1,))
