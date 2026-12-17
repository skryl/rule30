from unittest import TestCase

from research.compass.four_signed import compass_four_signed as signed
from research.compass.four.compass_four import COUNTER, TICKS, WIDTH, state, step
from research.compass.four_counter.compass_four_counter import advance
from research.general.orbits.orbits import cone, sample


class TestFourSigned(TestCase):
    def test_source(self):
        for y in range(-25, 25):
            for x in range(4):
                new = advance(x, y)
                self.assertEqual(signed.rank(*new), signed.rank(x, y) + 1)
                self.assertEqual(signed.raw(*new), step(COUNTER, signed.raw(x, y)))
                self.assertEqual((x, y) == (3, 0), signed.rank(x, y) == 0)

    def test_reference(self):
        self.assertEqual(signed.world(0), signed.BASE)
        self.assertEqual(signed.BASE.data, state(COUNTER, 11))
        self.assertEqual(int(signed.BASE.data[::-1], 2), 0x1041231C433AA7)
        self.assertEqual(len(signed.BASE.left), 155)
        self.assertTrue(signed.BASE.data.startswith(signed.MARKER))
        self.assertEqual(signed.world(-1, "python"), signed.world(-1))

    def test_exact_patches(self):
        for z in (-2, -1, 0, 1):
            current = signed.world(z)
            following = signed.world(z+1)
            self.assertEqual(current.start+len(current.data), WIDTH + z*TICKS)
            lo = min(current.start-TICKS, following.start) - 155
            stop = WIDTH + (z+1)*TICKS + 31
            _, (actual,) = sample(current, [(TICKS, lo, stop-lo)])
            self.assertEqual(actual, cone(following, lo, stop))

    def test_all_ticks(self):
        for x, y in ((0, -1), (2, 1), (3, 0), (0, 0), (2, 3)):
            hits, rows = signed.replay(x, y, 8)
            delay = -TICKS*signed.rank(x, y)
            self.assertEqual(hits, [delay] if delay >= 0 else [])
            self.assertEqual(rows[-1][2:4], (x, y+2))
            for tick, pos, a, b, fixed in rows:
                self.assertEqual(pos, tick-delay)
                self.assertEqual((a, b) == (3, 0), fixed == signed.MARKER)

    def test_nand(self):
        windows = []
        for t in range(10, 210, 10):
            windows.extend(((t+1, 2, 2), (t+7, 1, 1), (t+8, 0, 2)))
        _, cells = sample(signed.BASE, windows)
        values = set()
        for pair, saved, result in zip(cells[::3], cells[1::3], cells[2::3]):
            bit = int(pair != "11")
            self.assertEqual(saved, str(bit))
            self.assertEqual(result, f"{1-bit}{bit}")
            values.add(bit)
        self.assertEqual(values, {0, 1})

    def test_rejections(self):
        with self.assertRaises(ValueError):
            signed.install(4, -20)
        with self.assertRaises(ValueError):
            signed.replay(3, 0, -1)
