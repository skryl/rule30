from itertools import product
from unittest import TestCase, main, skipUnless

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE
from research.penta.twist.penta_twist import (TABLE, INITIAL, X_MASK, Y_MASK, append_probes, control, follow,
                         layout, prefix, replay, stamp, verify)
from research.general.rule30.rule30 import Row, words

ASSIGNMENTS = tuple(product((0, 1), repeat=2))


class TwistSource(TestCase):
    def test_generated_command(self):
        for x, y in ASSIGNMENTS:
            self.assertEqual(len(control(x, y)), 12)
            self.assertEqual(int(prefix(x, y)[5]), x ^ y)
            self.assertEqual(stamp(x, y), INITIAL ^ (x*X_MASK) ^ (y*Y_MASK))
        self.assertFalse(X_MASK & Y_MASK)

    def test_continuations(self):
        for x, y in ASSIGNMENTS:
            for u, v in product(words(2), repeat=2):
                p = layout(x, y, u, v)
                phase, now = list(TABLE.states(p.tape, len(p.tape)+5))[-1]
                self.assertEqual((phase, int(now[0])), (1, x ^ y))
                self.assertEqual(follow(p.tape)[1], x != y and u.count("1") < v.count("1"))
                for d in (0, 1):
                    self.assertEqual(follow(str(d)+now[1:], phase)[1],
                                     bool(d) and u.count("1") < v.count("1"))

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            layout(0, 7, "", "")
        with self.assertRaises(ValueError):
            layout(1, 0, "", "bad")

    def test_only_one_change(self):
        from research.hidden_tile.overview.hidden_tile import WORDS
        rings = {}
        for x, y in ASSIGNMENTS:
            p = layout(x, y, "", "")
            z = Row(f"{stamp(x, y):0116b}"[::-1], p.launch, right=WORDS[0])
            windows = []
            append_probes(p, windows)
            verify(z, windows)
            rings[x, y] = list(z.cone(p.launch, p.launch+115, 1))
        for y in (0, 1):
            for t, expected in ((0, [79, 80]), (1, [81])):
                a, b = rings[0, y][t], rings[1, y][t]
                self.assertEqual([i for i in range(116) if a[i] != b[i]], expected)


@skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
class TwistPhysical(TestCase):
    def test_all_settings(self):
        for x, y in ASSIGNMENTS:
            p = replay(x, y, "", "1")
            self.assertEqual(p.command, 177)
            self.assertEqual(p.pin, (1, 46911))
            self.assertEqual(p.halts, x != y)
            self.assertNotEqual(p.halts, p.edited_halts)
            self.assertEqual(p.first_hit, 315180 if x != y else None)
            self.assertEqual(p.edited_hit, 315180 if x == y else None)

    def test_even_an_enabled_pulse_can_miss(self):
        p = replay(1, 0, "", "")
        self.assertFalse(p.halts)
        self.assertIsNone(p.first_hit)
        self.assertIsNone(p.edited_hit)


if __name__ == "__main__":
    main()
