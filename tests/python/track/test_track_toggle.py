import unittest
from itertools import product

from research.track.stack import track_stack as stack
from research.track.toggle import track_toggle as toggle


class TestToggle(unittest.TestCase):
    def test_radius_one(self):
        for tape in product("01", repeat=5):
            row = toggle.Row.seed("".join(tape))
            for g in range(17):
                other = row.step()
                for i in range(10+2*g):
                    def old(field, delta=0):
                        return i+delta >= 0 and bool(getattr(row, field) & 1 << (i+delta))

                    west, center, east = (old("raw", k) for k in (-2, -1, 0))
                    lamp = old("lamp", -2)
                    near, far = old("near", -2), old("far", -2)
                    if not row.warm:
                        result = lamp, old("armed"), False, False, False, False
                    else:
                        armed = old("armed", -1)
                        out = old("outlet", -1)
                        pulse = (armed and not center) or old("pulse")
                        pending = lamp or old("scan")
                        sent, high = old("sent"), old("high")
                        if pending:
                            if not lamp and not east:
                                pending, sent, high, near = False, True, near, not near
                            elif not center:
                                pending, sent, high, far = False, True, far, not far
                            else:
                                sent, high = False, False
                        result = out, armed and center, pulse, pending, sent, high
                    expected = (west ^ (center or east), lamp, near, far, *result)
                    fields = ("raw", "lamp", "near", "far", "outlet", "armed", "pulse",
                              "scan", "sent", "high")
                    bits = tuple(bool(getattr(other, f) & 1 << i) for f in fields)
                    self.assertEqual(expected, bits)
                row = other

    def test_exact_delay(self):
        for word in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                a = stack.replay(word, rules, 410, "python")
                b = toggle.replay(word, rules, 411, "python")
                self.assertEqual(a.trigger, b.trigger)
                self.assertEqual(a.opening+1, b.opening)
                self.assertEqual([(g+1, x, v) for g, x, v in a.heads], b.heads)
                self.assertEqual([(g+1, x) for g, x in a.completions], b.completions)
                self.assertEqual(None if a.stop is None else a.stop+1, b.stop)

    def test_bad_inputs(self):
        for word, rules, until in (("", ("",), 1), ("1", (), 12), ("1", ("",), -1)):
            with self.assertRaises(ValueError):
                toggle.replay(word, rules, until, "python")

    @unittest.skipUnless(toggle.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for word in ("01", "11"):
            a = toggle.replay(word, ("0", "10"), 66001)
            b = stack.replay(word, ("0", "10"), 66000, "scalar")
            self.assertEqual([(t+1, x, v) for t, x, v in b.heads], a.heads)
            self.assertEqual([(t+1, x) for t, x in b.completions], a.completions)
            self.assertEqual((a.stop, a.cells), (65599, 6) if word == "01" else (None, 7))


if __name__ == "__main__":
    unittest.main()
