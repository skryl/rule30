from unittest import TestCase

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.counter.forward_loom_bobbin_counter import seed
from research.forward_loom_bobbin.exit.forward_loom_bobbin_exit import child
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import (
    all_cuts, allowed, clock, drive, rotor, safe, sweep,
)


class TestNeutral(TestCase):
    def test_cut_certificates(self):
        result = list(all_cuts())
        for name, count, live, stationary, limit in (
            ("Gear", 2462, 185, 16, 41),
            ("Rotor", 217, 0, 77, 3),
        ):
            rows = [t for n, _, t in result if n == name]
            self.assertEqual(sum(r.cuts for r in rows), count)
            self.assertEqual(sum(r.surviving for r in rows), live)
            self.assertEqual(sum(r.stationary for r in rows), stationary)
            self.assertEqual(max(r.longest_motion for r in rows), limit)

    def test_counter_is_the_actual_word(self):
        for bits in ("", "01", "00011011"):
            word = seed(bits)
            for p in PHASES:
                word = child(p, word)
            residues = clock(bits)
            self.assertEqual("".join(TABLE[r] for r in residues), word)
            self.assertEqual(drive(PHASES, residues), (PHASES[1:]+PHASES[:1], residues))
        with self.assertRaises(ValueError):
            clock("1")

    def test_nontrivial_payload(self):
        w = clock("1001")
        pulse = (1,)*137
        payload = (3,)*10+pulse[:59]+(3,)*5+pulse[59:]+(3,)*5
        q = payload
        for p in PHASES:
            q = sweep(p, q)
        self.assertEqual(q, pulse)
        self.assertEqual(drive(PHASES, payload+w)[1], pulse+w)
        self.assertEqual(drive(PHASES, pulse+w)[1], pulse+w)
        self.assertEqual(safe(PHASES*3), {1})

    def test_cursor_checks(self):
        shifted = (3, 1, 3, 3, 3, 3)
        self.assertEqual(send(0, shifted).write, 0)
        with self.assertRaisesRegex(ValueError, "productive"):
            sweep(0, shifted)
        with self.assertRaisesRegex(ValueError, "outgoing"):
            sweep(0, (0, 3))
        self.assertTrue(allowed(0, (3, 1)))
        self.assertFalse(allowed(0, (1, 3, 1)))

    def test_rotor_period(self):
        phases, words = rotor()
        self.assertEqual(drive(phases, words[0]), (phases[1:]+phases[:1], words[0]))
        self.assertFalse(safe(phases+(phases[0],)))
        self.assertEqual(drive(phases, (3,)*5+words[0])[1], words[0])
