import itertools
import unittest

from research.general.capture.capture import MASK, Query, Station, rewind, source_at
from research.general.packets.relay import evolve
from research.general.capture.wide_capture import Experiment


def words(n):
    return itertools.product((0, 1), repeat=n)


class CaptureTests(unittest.TestCase):
    def test_fast_all_pairs(self):
        for start, target, count in itertools.product(range(4), words(2), range(5)):
            q = Query(target, start, count)
            hits = [i for i, (w, _, _) in enumerate(q.generate(count)) if target == w]
            self.assertEqual(bool(hits), bool(source_at(q.start+q.cutoff) & 1))
            self.assertLessEqual(len(hits), 1)

    def test_fixed_receiver(self):
        for w, expected in (((1, 0), True), ((1, 1), False)):
            q = Query(w, 0, 2)
            _, detected, altered = q.replay()
            self.assertEqual(bool(detected), expected)
            self.assertNotEqual(bool(altered), expected)
        self.assertEqual(Query((1, 0), 0, 2).cutoff, 5)

    def test_blind(self):
        # All four rows have the identical receiver before any steps.
        station = Station(3)
        reference = station.assemble(1, -station.first-6)
        n = station.origin+station.first+6
        for a, b in words(2):
            x = 1+(a << 5)+(b << 6)
            self.assertEqual(station.assemble(x, -station.first-6) ^ reference,
                             (x ^ 1) << n)
            detected, _ = station.replay(x, periods=0)
            self.assertEqual(bool(detected), not (a or b))

    def test_adapter(self):
        rail = "101011100110101111001"
        self.assertEqual(rewind(MASK, 15, rail), rewind(MASK+(1 << 36), 15, rail))
        for k in range(64):
            for b in (0, 1):
                x = MASK | (b << 36) | (k << 37)
                self.assertEqual(evolve(x, 15) & 65535, (0x8710, 0x9210)[b])

    def test_clocked_comparisons(self):
        for mode in ("raw", "operations"):
            for program in words(2):
                q = Experiment(program, 0, mode)
                for first, n, target in itertools.product(range(4), range(5), words(2)):
                    _, hits, _ = q.pair(target, first, n, loops=3)
                    self.assertEqual(hits, [i for i in range(n) if q.value(first+i) == target])

    def test_wide_relations(self):
        for mode in ("raw", "operations"):
            e = Experiment((1,), 1, mode)
            for x, y in itertools.combinations(words(4), 2):
                lag = e.distinguish(x, y)
                self.assertNotEqual(e.relation(lag, x), e.relation(lag, y))
            for lag in range(16):
                _, bit, _ = e.trace(3, 16, lag)
                self.assertEqual(bit, 1)
                _, bit, _ = e.trace(3, 32, lag)
                self.assertEqual(bit, 0)


if __name__ == "__main__":
    unittest.main()
