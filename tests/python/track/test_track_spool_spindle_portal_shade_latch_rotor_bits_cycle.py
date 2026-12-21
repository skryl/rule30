from itertools import product
from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE
from research.track.spool.spindle_portal_shade_latch_rotor import ENCODE
from research.track.spool.spindle_portal_shade_latch_rotor_bits_cycle import source
from research.track.spool.spindle_portal_shade_latch_rotor_control import ACTS
from research.track.spool.spindle_portal_shade_latch_rotor_feed_return import install, replay


def apply(code, q):
    for k in code:
        q = int(ACTS[k].action[q])
    return q


class IdleTest(TestCase):
    @skipUnless(EXE.is_file(), "build orbit_fast for full replays")
    def test_all_five_positive_inputs(self):
        base = None
        reached = {0: set(), 1: set()}
        for x, y, z, a, b in product(range(2), repeat=5):
            q = source(x, y, z, "APQTR", 0x10, f"{a}{b}")
            self.assertEqual(q.pins(0), (-10164, -10167))
            m = install(q, 2, 0, "QTA", 0x42)
            row = m.drive.row
            if base is None:
                base = row
            self.assertEqual((row.start, row.left, row.right), (base.start, base.left, "0"))
            changed = {row.start+j for j, (u, v) in enumerate(zip(base.data, row.data, strict=True))
                       if u != v}
            pins = ({-4, -7, -8, -12, -13} if x else set())
            pins.update({-9, -10} if y else set())
            pins.update({-3, -5, -6} if z else set())
            pins.update(q.pins(0) if a else set())
            pins.update(q.pins(1) if b else set())
            self.assertEqual(changed, pins)
            self.assertTrue(all(row[j] == 1 and base[j] == 0 for j in changed))
            v = int(apply("APQTR", x+2*y+4*z) == 4)
            lo, hi = v ^ a, v ^ a ^ b
            _, i, p, labels, bit, visits = replay(m, 3)
            self.assertEqual((i, p), (lo+hi, hi))
            self.assertEqual(labels[0], ENCODE[0][lo+2*hi])
            reached[v].add(labels[0])
            self.assertEqual(labels[-1], apply("QTA", labels[0]))
            self.assertEqual(bit, 0x42 >> labels[-1] & 1)
            self.assertEqual(visits, str(bit)*3)
        self.assertEqual(reached, {v: set(ENCODE[0]) for v in range(2)})

    def test_invalid(self):
        with self.assertRaises(ValueError):
            source(2, 0, 1, "A", 0x10, "01")
        with self.assertRaises(ValueError):
            source(0, 1, 1, "B", 0x10, "01")
