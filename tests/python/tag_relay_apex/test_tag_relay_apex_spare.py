import os
import unittest

from research.hidden_tile.holly_apex_retry.hidden_tile_holly_apex_retry import APPEND, VALUES, source, update
from research.tag_relay_apex.spare.tag_relay_apex_spare import L, WINDOW, command, replay, spare, swap


class SpareTests(unittest.TestCase):
    def test_vacant(self):
        for op in APPEND:
            for cursor in range(13):
                self.assertNotIn(spare(op, cursor), (13, 15))
                for v in range(16):
                    self.assertEqual(swap(op, cursor, swap(op, cursor, v)), v)
        for bad in (("X", 0), ("H", 13), ("I", -1)):
            with self.assertRaises(ValueError):
                spare(*bad)
        with self.assertRaises(ValueError):
            replay(2)

    def test_all_sources(self):
        # Track every initial word for all 13 pops and every next instruction.
        for op in APPEND:
            for right in APPEND:
                for v in (*range(12), 14, 15):
                    w = "1"*(v+1) if v < 12 else "0"+"1"*12 if v == 14 else ""
                    for t in range(13):
                        nxt = (op, t+1) if t < 12 else (right, 0)
                        self.assertNotEqual(v, spare(op, t))
                        self.assertEqual(v == 15, not w)
                        self.assertEqual(v == 14, w.startswith("0"))
                        i = VALUES.index(swap(op, t, v))
                        self.assertNotEqual(i, 6)
                        w = source(w, op, t)
                        for allow in (False, True):
                            f = command(op, t, nxt, allow)
                            self.assertEqual(f[5], f[6])
                            actual = swap(*nxt, VALUES[f[i]])
                            self.assertEqual(actual, update(op, t, v, permit=allow))
                            self.assertEqual(actual == 15, not w and allow)
                        v = update(op, t, v)

    def test_masked_transition(self):
        for op in APPEND:
            for t in range(13):
                nxt = (op, (t+1) % 13)
                for flag in (False, True):
                    f = command(op, t, nxt, flag)
                    self.assertEqual(f[3], f[5])
                    self.assertEqual(f[6], f[5])
                    self.assertEqual(f[5], 5 if flag else 3)

    @unittest.skipUnless(os.environ.get("APEX_SPARE_FULL"), "two 2,315,814-tick cones")
    def test_full(self):
        live = replay(0)
        self.assertEqual(live.phases, (9, 3, 5, 5, 5))
        self.assertEqual(live.words, ("0000", "0000", "0000", "0010", "0110"))
        self.assertEqual(live.reports, ((2*L, "blank"), (3*L, "nick"), (4*L, "pass")))
        self.assertEqual(live.nicked, (3*L+2104,))
        self.assertEqual(live.intact, (4*L+2109,))
        control = replay(4)
        self.assertEqual(control.phases, (11, 15, 4, 2, 9))
        self.assertEqual(control.reports, ())
        self.assertEqual(len(control.secondary), 4*L+WINDOW)


if __name__ == "__main__":
    unittest.main()
