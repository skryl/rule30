"""Adversarial and ordinary input checks for the stationary detector."""
import unittest

from research.penta.difference.penta_difference import BURST
from research.penta.input.penta_input import PIN, direct, observe, plan, shift


class Input(unittest.TestCase):
    def test_baseline(self):
        r = observe(12500, incoming=[])
        self.assertIsNone(r.mismatch)
        self.assertIsNone(r.end)
        self.assertEqual(r.opportunities, tuple(range(442, 12501, 442)))
        self.assertEqual(r.writes, ())

    def test_plans(self):
        for bits in ("0000", "10001", "0110", "0001110001"):
            for moving in (False, True):
                guess = bits.find("1")
                due = None if guess < 0 else 1224+(1326 if moving else 442)*(guess+1)
                r = observe(8200, writes=plan(bits, moving=moving))
                self.assertEqual((r.end, r.mismatch), (due, due))
                if due:
                    self.assertEqual(r.column[due-8:due+1], BURST)

    def test_history(self):
        for t, mark in ((1, 442), (441, 442), (442, 442), (443, 884), (903, 1326)):
            r = observe(4000, incoming=range(t, 4001))
            self.assertEqual(r.writes[0], (mark, PIN, 1))
            self.assertTrue(all(d <= mark or d > mark+136 for d in r.opportunities))
            self.assertEqual((r.end, r.mismatch), (mark+1224, mark+1224))

    def test_unprotected_suffix(self):
        changes = [(442, PIN, 1)]
        for k in range(136, 1350):
            for off in (0, 1, 4):
                changes.append((442+k, PIN+off, (k ^ (k >> off)) & 1))
        r = observe(2300, writes=changes)
        self.assertEqual((r.end, r.mismatch), (1666, 1666))

    def test_wires(self):
        b = [4, 14, 34]
        times = [39*k+8 for k in b]
        sites = [-18*k-1 for k in b]
        land = shift(times, sites, 3300)
        self.assertEqual(land, [57*k+188 for k in b])
        hold = shift(times, sites, 3300, hold=True)
        self.assertEqual(hold, [442*((t-1)//442+1) for t in land])
        _, r = direct(3500, hold)
        _, slow = direct(3500, hold, "python")
        self.assertEqual(slow, r)
        self.assertEqual(observe(3500, incoming=land).end, r.end)
        self.assertEqual(r.end, 1666)
        retry = observe(3500, incoming=land[1:])
        self.assertEqual(retry.end, hold[1]+1224)

    def test_bad(self):
        for action in (lambda: plan("002"), lambda: observe(-1),
                       lambda: observe(20, incoming=[0]), lambda: direct(10, [-5]),
                       lambda: shift([1], [180], 14)):
            with self.assertRaises(ValueError):
                action()
