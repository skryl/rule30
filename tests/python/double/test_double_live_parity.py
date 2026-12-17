from unittest import TestCase

from research.double.live_parity import double_live_parity as parity
from research.double.live_scale import double_live_scale as sc
from research.double.live.double_live import seed
from research.general.orbits.orbits import sample
from research.two.halve.two_halve import STRIDE, WORD, levels


def hits(row, ticks, flip=None):
    _, raw = sample(row, ((t, -64, len(WORD)) for t in range(ticks+1)),
                    flip=flip)
    return [t for t, window in enumerate(raw) if window == WORD]


class ParityTest(TestCase):
    def test_transfer_bits_select_next_rate(self):
        v = parity.replay(True, 4, 4, word=27)
        phases = [(t, s.x+s.y, s.pc.phase, s.pc.fast) for t, s in v
                  if s.pc.label == "test" and s.pc.fresh and not s.pc.half]
        self.assertEqual(phases, [(0, 4, 1, True), (13952, 6, 1, True),
                                  (27904, 9, 0, False)])
        # Read the physical bit directly after both reload decisions.
        row = sc._prefix_from_streams(parity.ruler(True, 4), sc.operand(1, 4, 4),
                                      27, 27904)
        _, bits = sample(row, [(13824+58, 1, 1), (27776+58, 1, 1)])
        self.assertEqual(bits, ["1", "0"])

    def test_mode_changes_outcome(self):
        for mode, total, decision in ((False, 1, "reject"), (True, 3, "stop")):
            v = parity.replay(mode, 2, 2, word=31, backend="python")
            self.assertEqual([state.y for t, state in v if t == 2432], [total])
            self.assertEqual(v[-2][0], 4736)
            self.assertEqual(v[-2][1].pc.phase, mode)
            self.assertEqual(v[-1], (4795, sc.State(sc.PC(decision), int(mode), 0)))
        # Same reversal with the other residue of the odd quotient.
        for mode in (False, True):
            v = parity.replay(mode, 6, 6, word=0xAE)
            self.assertEqual(v[-1][1].pc.label, "reject" if mode else "stop")

    def test_physical_bit_and_intervention(self):
        ticks = STRIDE*19*levels(18)+128
        for mode in (False, True):
            row = parity.install(mode, 2, 2, word=99)
            self.assertEqual(hits(row, ticks), [4795] if mode else [])
            self.assertEqual(hits(row, ticks, (4794, 1)), [] if mode else [4795])
            original = parity.observe(mode, 2, row, ticks)
            changed = parity.observe(mode, 2, row, ticks, flip=4794)
            self.assertEqual(original[:-1], changed[:-1])
            self.assertEqual(changed[-1][1].label, "reject" if mode else "stop")
            with self.assertRaises(ValueError):
                parity.observe(mode, 2, row, 5000, flip=4793)

    def test_veto_protects_against_other_stripes(self):
        b = parity.ruler(False, 2)
        c = sc.operand(1, 2, 2)
        ticks = STRIDE*19*levels(18)+1
        for value in ("0", "1"):
            stripes = "".join(value+v for v in b[1::2])
            self.assertEqual(hits(seed(stripes, c), ticks), [4795] if value == "1" else [])
        self.assertEqual(b[1::2], parity.ruler(True, 2)[1::2])

    def test_even_valuation_and_zero(self):
        for mode in (False, True):
            for n in range(5):
                v = parity.replay(mode, n, n)
                expected = n == 1 or (n == 2 and mode)
                self.assertEqual(v[-1][1].pc.label, "stop" if expected else "reject")
            with self.assertRaises(ValueError):
                parity.replay(mode, 2, 3)
