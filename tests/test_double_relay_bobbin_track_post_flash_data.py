import unittest

from research.double_relay_bobbin_track.post_flash_data import double_relay_bobbin_track_post_flash_data as data


class Data(unittest.TestCase):
    def test_literal(self):
        for a, b in data.INPUTS:
            x = data.board(a, b)
            self.assertEqual((x.start, len(x.data), len(x.left), x.right), (9, 31, 143, "0"))
            for c, d in data.INPUTS:
                y = data.board(c, d)
                changes = {j for j in range(9, 40) if x[j] != y[j]}
                self.assertEqual(changes, ({35, 36} if a != c else set()) |
                                 ({32, 33} if b != d else set()))

    def test_contacts(self):
        coords = [((121, 146), (169, 192)), ((193, 219), (241, 266)),
                  ((155, 183), (427, 454)), ((227, 255), (499, 526))]
        for (a, b), endpoints in zip(data.INPUTS, coords):
            for e, f in data.INPUTS:
                movie = data.replay(a, b, e, f)
                self.assertEqual((movie.first, movie.second), endpoints)
                self.assertEqual(movie.contacts, (a, 1 - b))
                self.assertEqual(data.read(movie.column), (a ^ e, b ^ f))

    def test_delay_search(self):
        x, y = data.search()
        self.assertIn(1298, x)
        self.assertIn(2774, y)

    def test_anchor_required(self):
        for column in ("1" * 3000, "00", "0" * 2775):
            with self.assertRaises(ValueError):
                data.read(column)


if __name__ == "__main__":
    unittest.main()
