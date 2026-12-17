from unittest import TestCase

from research.compass.four_counter import compass_four_counter as counter
from research.compass.four.compass_four import COUNTER, RAYS, TICKS, WIDTH, state
from research.general.orbits.orbits import sample


class TestFourCounter(TestCase):
    def test_program(self):
        x, y = 1, 0
        for n, word in enumerate(counter.clipped(counter.BASE, 0, 32)):
            d, b, a, c = x % 2, y % 2, x // 2, y // 2 % 2
            raw = d*8 + b*4 + a*2 + c
            self.assertEqual(word, int(state(COUNTER, raw)[::-1], 2))
            self.assertEqual(counter.rank(x, y), n)
            x, y = counter.advance(x, y)

    def test_decoder(self):
        reader = counter.calibrate(6)
        self.assertEqual(reader.taps, (-2, -5, -6, -8, -11, -13))
        depth = 13
        x, y = 1, 0
        for word in counter.clipped(counter.BASE, depth, 16*72):
            seen = []
            def bit(j):
                seen.append(j)
                return word >> (depth+j) & 1
            self.assertEqual(reader.read(bit), (x, y % 256))
            self.assertEqual(tuple(seen), RAYS + reader.taps)
            x, y = counter.advance(x, y)

    def test_full_reinstallation(self):
        # Compare the complete patch, including the moving left boundary.
        x, y = 3, 1
        row = counter.install(x, y)
        new = counter.install(*counter.advance(x, y))
        _, (actual,) = sample(row, [(TICKS, TICKS+new.start, len(new.data))])
        self.assertEqual(actual, new.data)
        self.assertEqual(row.start, -2*TICKS*counter.rank(x, y))
        self.assertEqual(len(row.data) + row.start, WIDTH)

    def test_one_orbit(self):
        for x, y, width in ((1, 0, 0), (0, 3, 4), (2, 5, 1)):
            records = list(counter.replay(x, y, 32, width))
            self.assertEqual(records[0][1:3], (x, y))
            self.assertEqual(records[-1][1:4], (x, y+8, (y+8) % (4 << width)))

    def test_separation(self):
        taps = counter.calibrate(2).taps
        for i, tap in enumerate(taps):
            windows = [(tick, tap+tick, WIDTH-tap) for tick in (0, 1, 255, TICKS, 1025)]
            low = sample(counter.install(1, 0), windows)[1]
            high = sample(counter.install(1, 4 << i), windows)[1]
            for off, on in zip(low, high):
                self.assertNotEqual(off[0], on[0])
                self.assertEqual(off[1:], on[1:])

    def test_rejections(self):
        for x, y in ((-1, 0), (4, 1), (0, -1)):
            with self.assertRaises(ValueError):
                counter.install(x, y)
        with self.assertRaises(ValueError):
            counter.calibrate(-1)
