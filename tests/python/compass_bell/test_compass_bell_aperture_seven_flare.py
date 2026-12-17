import unittest

from research.compass_bell.seven_flare import compass_bell_aperture_seven_flare as flare


class FlareTests(unittest.TestCase):
    def test_two_tails_and_arrival(self):
        for m in (0, 3):
            d = flare.due(m)
            west, start, data, right = flare.encode(m, 1)
            self.assertEqual(right, (0,))
            self.assertEqual(start, -286*d-4)
            self.assertEqual(start + len(data), 157)
            self.assertEqual(len(west), 2145)
            radius = -start + len(west)
            x = flare.preload(m, 1, radius)
            self.assertEqual(int("".join(map(str, data[::-1]+west)), 2), x)
            y = flare.preload(m, 0, radius)
            self.assertEqual((x ^ y).bit_length()-1, radius-d)
            for _ in range(d):
                x = (x << 1) ^ (x | (x >> 1))
                y = (y << 1) ^ (y | (y >> 1))
            self.assertEqual((x ^ y) >> d, 1 << (radius-d))

    def test_source_literal(self):
        for m in (0, 3, 21):
            x, y = [flare.well.tokens(flare.prepare(m, b)) for b in (0, 1)]
            self.assertEqual(len(x), len(y))
            self.assertEqual([(a, b) for a, b in zip(x, y) if a != b], [(930, 945)])

    def test_direct(self):
        for bit in (0, 1):
            frame = flare.prepare(0, bit)
            for t in range(30):
                if frame.t in (15, 27, 29):
                    small = frame._replace(k=len(frame.data).bit_length())
                    self.assertEqual(flare.quay.direct(small, cell=flare.cell),
                                     flare.quay.advance(small, timed=True, cell=flare.cell))
                frame, _, _ = flare.quay.advance(frame, cell=flare.cell)

    def test_full_word(self):
        for m in (0, 2, 17):
            for bit in (0, 1):
                events = flare.replay(m, bit, m+8)
                self.assertEqual([t for t, _ in events], [15*i+13 for i in range(m+8)])
                self.assertEqual([t for t, p in events if p.phase],
                                 [15*m+28+30*i for i in range(4)] if bit else [])
        indices = [p.index for _, p in flare.replay(1, 1, 5, timed=True)]
        self.assertTrue(all(a+2**(15*(n+1)) < b
                            for n, (a, b) in enumerate(zip(indices, indices[1:]))))
