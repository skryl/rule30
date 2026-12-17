import unittest

from research.general.orbits.orbits import EXE
from research.transit.film import transit_film as film


class FilmTests(unittest.TestCase):
    def test_edges_and_silent_witnesses(self):
        for layout in (film.QUEUE, film.RING):
            layout.silent()
            _, rows = film.left(layout, "python")
            self.assertEqual(len(rows), 2*layout.left_depth)

    def test_periodic_closure(self):
        self.assertEqual(film.blocked([7, 1, 0, 0], 3), 4)
        with self.assertRaisesRegex(AssertionError, "avoiding path"):
            film.blocked([1, 2, 0, 4, 1], 3)
        self.assertEqual(film.rotate(5, 4, -1), 10)
        self.assertEqual(film.rotate(5, 4, 3), 10)

    @unittest.skipUnless(EXE.is_file(), "full replay uses orbit_fast")
    def test_every_pair(self):
        order = [(kind, pair) for kind in ("space", "time")
                 for pair in ("00", "01", "10", "11")]
        for layout, expected in (
            (film.QUEUE, [(20, 9, 16), (30, 14, 17), (27, 15, 17), (7, 8, 16),
                          (30, 9, 16), (30, 12, 15), (8, 8, 15), (31, 14, 17)]),
            (film.RING, [(62, 12, 10), (17, 45, 17), (18, 37, 17), (26, 14, 7),
                         (145, 11, 16), (338, 23, 13), (27, 14, 14), (18, 45, 16)]),
        ):
            _, result = film.replay(layout)
            self.assertEqual(result, dict(zip(order, expected, strict=True)))
