from unittest import TestCase

from research.moving.link_angle import moving_link_angle as angle
from research.moving.link_angle.moving_link_angle_table import page, search


class MovingLinkAngleTable(TestCase):
    def test_references(self):
        for p in (0, 85, 433):
            book = search(p)
            self.assertEqual(book[-1][:3], (0, 1, 1-angle.bit(p+1)))
            self.assertLessEqual(book[-1][4], 263)
            self.assertLessEqual(book[-1][5], 128)
            for i, (_, _, _, k, u, v, *children) in enumerate(book):
                self.assertIn(k, (0, 1, 2))
                dt = (0, 1, -1)[k]
                for j in children:
                    self.assertTrue(-1 <= j < i)
                    if j >= 0:
                        self.assertLessEqual(book[j][4], u+dt)
                        self.assertLessEqual(book[j][5], v-dt)

    def test_packed_preimages(self):
        p = 85
        book = search(p)
        n = len(book)
        data = page(p, book, n)
        self.assertTrue(any(row[3] == 2 for row in book))
        for i, (t, w, z, k, *_rest) in enumerate(book):
            item = data >> (152*i) & ((1 << 152)-1)
            self.assertEqual(item >> 29 & ((1 << 54)-1), z)
            if k == 2:
                guard = 1 + angle.crest(t) - angle.crest(t-1)
                back = data >> (152*n + 232*(item >> 145))
                for pair in range(4):
                    word = back >> (58*pair) & ((1 << 58)-1)
                    self.assertEqual(word >> (w+guard), pair)
                    image = word ^ ((word >> 1) | (word >> 2))
                    self.assertEqual(image >> guard & ((1 << w)-1), z)
