"""Independent cone tests for the added one in Snapshot.Width."""

from pathlib import Path
from unittest import TestCase

from research.track.snapshot_cook.track_snapshot_cook import LAST, SPATIAL, TEMPORAL, movie, survey, table


class TestSnapshotCook(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.space, cls.time = survey()

    def test_directions(self):
        self.assertEqual(self.space[int("01101001101000", 2)], (73, 11))
        self.assertEqual(self.time[int("110101010111111", 2)], (199, 90))
        for live in [(0,), (0, 304, 307, 321)]:
            rows = movie(330, live)
            self.assertEqual(rows[73][341:355], bytes(map(int, SPATIAL)))
            self.assertEqual(bytes(r[420] for r in rows[199:214]), bytes(map(int, TEMPORAL)))

    def test_left_boundary_is_essential(self):
        # Rule 30 is permutive in its left input. Flipping exactly the
        # western endpoint flips just the first or last sample here.
        rows = movie(310, (0, -62))
        self.assertEqual(rows[73][321:335], bytes(map(int, "1" + SPATIAL[1:])))
        rows = movie(310, (0, -123))
        self.assertEqual(bytes(r[400] for r in rows[199:214]),
                         bytes(map(int, TEMPORAL[:-1] + "0")))

    def test_certificate(self):
        path = Path(__file__).resolve().parents[3] / "Rule30/TrackSnapshotCookTable.lean"
        self.assertEqual(table((self.space, self.time)), path.read_text())

    def test_full_coverage(self):
        # An independent packed update in the frame moving west.
        packed = [1]
        for _ in range(LAST):
            u = packed[-1]
            packed.append((u << 2) ^ (u | (u << 1)))

        def read(t, i):
            return 0 if i < -t else (packed[t] >> (i + t)) & 1

        for hits, width, end, bound, vertical in [
                (self.space, 14, 491, 854, False),
                (self.time, 15, 739, 1328, True)]:
            self.assertEqual(len(hits), 1 << width)
            self.assertEqual(max(t for t, _ in hits.values()), end)
            self.assertEqual(max(t + i + width for t, i in hits.values()), bound)
            self.assertLessEqual(bound, 122880)
            for expected in range(1 << width):
                t, i = hits[expected]
                actual = 0
                for k in range(width):
                    bit = read(t + k, i) if vertical else read(t, i + k)
                    actual = (actual << 1) | bit
                self.assertEqual(actual, expected)
