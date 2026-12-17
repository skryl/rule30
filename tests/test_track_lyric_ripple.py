from itertools import product
import unittest

from research.compass_queue.overview.compass_queue import body
from research.track_lyric.ripple.track_lyric_ripple import (BEGIN, IDLE, ROOT, Book, Command, arithmetic,
                                gate, issue, scan, write)


class Ripple(unittest.TestCase):
    def setUp(self):
        self.book = Book(4, ((2, body("11")), (1, body("1"))))

    def test_dyadic_taps(self):
        # A stale reset front and arbitrary right boundary never leak inward.
        old = ROOT._replace(count=3, digit=1, carry=1, slow=True, fence=True,
                            marks=(True, True), delivered=True, high=234)
        dirty = [ROOT]+[old]*110
        clean = [ROOT]+[IDLE]*110
        for t in range(1, 110):
            for line in dirty, clean:
                z = gate(self.book, True, t == 64, t % 7 == 0,
                         line[0], line[0], line[1])
                line[:-1] = [z] + [
                    gate(self.book, False, True, True, l, c, r)
                    for l, c, r in zip(line, line[1:], line[2:])]
            self.assertEqual(dirty[:t+1], clean[:t+1])
            for x, cell in enumerate(dirty[:min(33, t+1)]):
                tap = x == 0 or (x & (x-1) == 0 and t >= 3*x)
                self.assertEqual(cell.tap, tap)
                if tap:
                    age = t-x
                    self.assertEqual(cell.digit, (age >> x.bit_length()) & 1)
                    self.assertEqual(cell.count, min(3, age >> x.bit_length()))
                self.assertEqual(cell.fence, x == 16 and t >= 64+x)

    def test_decode(self):
        for h in range(256):
            wind = BEGIN
            for i in range(8):
                wind, token = issue(self.book, wind, (3*h >> i) & 1)
                self.assertEqual(token[0], (h >> i) & 1)
                self.assertLess(wind[2], 3)

    def test_buffer(self):
        width = 4*64+8
        for slot, bit, head, last in product(range(2), repeat=4):
            for q in range(width):
                self.assertIn(write(self.book, (slot, bit), (head, last), q), range(width))

    def test_timer(self):
        self.assertEqual(scan(self.book, 512, 3*383),
                         Command((1, 1), 32, 3, 9248, 33824))
        for a, s in ((60, 90), (512, 512), (512, 1536)):
            with self.assertRaises(ValueError):
                scan(self.book, a, s)

    def test_source_dates(self):
        self.assertEqual(arithmetic("0", "0", 40), (39, True))
        self.assertEqual(arithmetic("0111", "01101", 32), (32, False))
        with self.assertRaises(ValueError):
            arithmetic("1", "1", 1)


if __name__ == "__main__":
    unittest.main()
