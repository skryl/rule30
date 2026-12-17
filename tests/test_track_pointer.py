from itertools import product
import unittest

from research.track.needle import track_needle as needle
from research.track.pointer import track_pointer as pointer


class PointerTests(unittest.TestCase):
    def test_boundaries(self):
        with self.assertRaises(ValueError):
            pointer.Reader(())
        with self.assertRaises(ValueError):
            pointer.Reader(("2",))
        for tape, rules in (("0", ("0101",)), ("1", ("",))):
            r = pointer.replay(tape, rules, 8, "python")
            self.assertEqual(r.halt, 3)
            self.assertEqual(r.mirrors, [])

    def test_chase(self):
        for span in (1, 2, 5, 8, 32):
            for decision in (0, span, 2*span-1):
                for extra in (0, 1, 4):
                    field = pointer.Field()
                    fired = []
                    last = decision+(4+2*extra)*span
                    for t in range(last+1):
                        if field.step():
                            fired.append(t)
                            if len(fired) <= extra:
                                field.emit("out", len(fired) == extra)
                        if t == decision:
                            field.emit("third", extra == 0)
                        if t == span:
                            field.emit("half")
                        if t == 2*span:
                            field.emit("pursuer")
                        if "mirror" in field.particles:
                            self.assertEqual(field.particles["mirror"][0], span)
                        self.assertLessEqual(len(field.particles), 3)
                    self.assertEqual(fired, [decision+(4+2*i)*span for i in range(extra+1)])
                    self.assertFalse(field.particles)

    def test_early_admission(self):
        for word in ("0", "1"):
            r = pointer.replay("1", (word,), 110, "python")
            self.assertEqual(r.mirrors[0], (17, 8))
            self.assertEqual(r.completions[0], 3+8*pointer.body(word))
            self.assertEqual(r.heads[1][1], int(word))

    def test_short_sources(self):
        for tape in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                a = pointer.replay(tape, rules, 450, "python")
                b = needle.replay(tape, rules, 450, "python")
                self.assertEqual(a.halt, b.halt)
                self.assertEqual(a.heads, b.heads)

    @unittest.skipUnless(pointer.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for word in ("01", "11"):
            a = pointer.replay(word, ("0", "10"), 33000)
            b = pointer.replay(word, ("0", "10"), 33000, "scalar")
            self.assertEqual(a[1:], b[1:])
            if word == "01":
                self.assertEqual(a.mirrors, [(139, 64), (12235, 4096)])
                self.assertEqual(a.completions, [3, 2459, 19019, 20427, 32715])
                self.assertEqual(a.heads[2], (2635, 1))
                self.assertEqual(a.halt, 32715)
            else:
                self.assertEqual(a.mirrors, [(137, 64), (1481, 512)])
                self.assertEqual(a.completions, [259, 19737, 19913])
                self.assertEqual(a.heads[2], (19913, 0))
                self.assertIsNone(a.halt)


if __name__ == "__main__":
    unittest.main()
