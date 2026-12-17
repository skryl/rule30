from itertools import product
import unittest

from research.general.bank.recurrent_bank import compact, compiled, replay, seed

PAIRS = tuple(product((0, 1), repeat=2))


def scalar(row, last, replacements):
    """Read ordinary physical coordinates, with blank tails."""
    data = [0, 0]+list(map(int, row.data))+[0, 0]
    for t in range(last+1):
        start = row.start-t-2
        for i, value in replacements.get(t, ()):
            data[i-start] = value
        yield t, start, data
        data = [0, 0]+[a ^ (b | c) for a, b, c in zip(data, data[1:], data[2:])]+[0, 0]


def cells(state, i):
    _, start, line = state
    return line[i-start], line[i+4-start]


class BankTest(unittest.TestCase):
    def test_compilers_and_raw_inputs(self):
        for n in (1, 2, 5, 10):
            base = seed(0, 0, n)
            self.assertEqual(base.data[:-13], compiled(n))
            self.assertEqual(base.start, -52*n)
            for u, v in PAIRS:
                row = seed(u, v, n)
                changes = [j for j in range(row.start, 13) if row[j] != base[j]]
                self.assertEqual(changes, [j for j, b in ((0, u), (4, v)) if b])

    def test_clock(self):
        for u, v in PAIRS:
            events = list(replay(u, v, 60))
            visits = [e.tick//36 for e in events if e.available]
            self.assertEqual(visits, [0]+list(range(2+u-v, 60, 3)))
            self.assertEqual(events[0].initial, (u, v))
            self.assertEqual(events[0].second, (u ^ v, v))
            if not v:
                self.assertEqual(events[0].command, f"{1-u}0111001101")
            self.assertTrue(all(e.marker == ((1-u)&v, u&(1-v)) for e in events[::3]))

    def test_both_writes_at_arbitrary_visits(self):
        for (u, v), (b, e), visit in product(PAIRS, PAIRS, (0, 1, 4)):
            k = 3*visit
            rows = list(replay(1, 0, k+12, visit, (u, v), (b, e)))
            a, q = (1-u)&v, u&(1-v)&b
            self.assertEqual(rows[k].initial, (u, v))
            self.assertEqual(rows[k].second, (b, e))
            self.assertTrue(all(r.marker == (a, q) for r in rows[k::3]))
            later = [r.tick//36-k for r in rows[k+1:] if r.available]
            self.assertEqual(later, list(range(2+q-a, 12, 3)))

    def test_physical_shifted_sites(self):
        row = seed(1, 0, 8)
        for (u, v), (b, e) in zip(PAIRS, reversed(PAIRS)):
            edits = {108: ((-48, u), (-44, v)), 113: ((-43, b), (-39, e))}
            events = list(replay(1, 0, 8, 1, (u, v), (b, e)))
            rows = list(scalar(row, events[-1].tick+32, edits))
            for r in events:
                self.assertEqual(cells(rows[r.tick], r.site), r.initial)
                self.assertEqual(cells(rows[r.tick+5], r.site+5), r.second)
                self.assertEqual(cells(rows[r.tick+32], r.site-14), r.marker)

    def test_parallel_windows(self):
        for second in (None, PAIRS, tuple(reversed(PAIRS))):
            row = compact(PAIRS, 4)
            pins = [j*(52*4+13) for j in range(4)]
            edits = {}
            if second is not None:
                edits[5] = [(i+5+4*k, w[k]) for i, w in zip(pins, second)
                            for k in (0, 1)]
            rows = list(scalar(row, 140, edits))
            for j, (u, v) in enumerate(PAIRS):
                b = second[j][0] if second else u ^ v
                for m in (0, 1):
                    self.assertEqual(cells(rows[32+108*m], pins[j]-14-48*m),
                                     ((1-u)&v, u&(1-v)&b))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            seed(2, 0, 1)
        with self.assertRaises(ValueError):
            list(replay(0, 0, 1, 3, first=(0, 0)))


if __name__ == "__main__":
    unittest.main()
