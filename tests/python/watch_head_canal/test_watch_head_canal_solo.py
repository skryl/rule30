from itertools import product
import unittest

from research.watch_head_canal.solo import watch_head_canal_solo as solo


class SoloTests(unittest.TestCase):
    def test_phase(self):
        for k in range(3):
            a = 1 << (3*k)
            shift = solo.offset(k+1)
            self.assertLess(shift, 8*a)
            self.assertEqual((shift-solo.offset(k)) % (2*a), 0)
            for tape in ("", "0", "1", "00", "01", "10", "11", "00001110"):
                t = (shift+solo.age(k, tape)) % (8*a)
                bit = solo.frame(t) >> (solo.SPACE+solo.pin(k)) & 1
                self.assertEqual(bit, int(bool(tape)))

    def test_blind(self):
        for t in (0, 1, 31, 256):
            self.assertEqual(solo.adapter(0, t), solo.adapter(1 << (2*t), t))
            j, _ = solo.geometry(t, 3)
            self.assertGreater(j-32-42*t, t)
            self.assertEqual((j+116-25*t) % 137, 0)
        with self.assertRaises(ValueError):
            solo.geometry(1, -1)

    @unittest.skipUnless(solo.EXE.is_file(), "make orbit_fast")
    def test_native(self):
        for key, flip in product(("", "0", "1"), (False, True)):
            z = solo.upper(key, 1)
            tick, tape = solo.schedule(key, 1)
            self.assertEqual(tick, 768)
            expected = int(bool(tape) ^ flip)
            result = solo.replay(z, tick, flip=flip)
            self.assertEqual(result[1:], (expected, None if expected else 119438))
            self.assertEqual(solo.replay(z, tick, flip=flip, backend="scalar",
                                         remote=False)[1], expected)

    @unittest.skipUnless(solo.EXE.is_file(), "make orbit_fast")
    def test_remote_control(self):
        for t in (0, 1, 20):
            for b in (0, 1):
                result = solo.replay(b << (2*t), t, 1)
                self.assertEqual(result[1], b)
                self.assertEqual(result[2], None if b else solo.geometry(t, 1)[1])
        self.assertEqual(solo.replay(solo.upper("1", 2), 6912, remote=False)[1], 1)


if __name__ == "__main__":
    unittest.main()
