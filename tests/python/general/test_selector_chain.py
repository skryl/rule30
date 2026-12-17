from itertools import product
import unittest

from research.general.chain.selector_chain import prefix, replay, seed


def scalar(row, last, edit=None):
    """Ordinary physical coordinates with one extra cell at each end per tick."""
    data = [0, 0]+list(map(int, row.data))+[0, 0]
    for t in range(last+1):
        start = row.start-t-2
        if edit is not None and t == edit[0]:
            data[edit[1]-start] ^= 1
        yield t, start, data
        data = [0, 0]+[a ^ (b | c) for a, b, c in zip(data, data[1:], data[2:])]+[0, 0]


class ChainTest(unittest.TestCase):
    def test_raw_sites(self):
        for n in (0, 1, 6):
            baseline = seed(0, 0, n)
            self.assertEqual(baseline.start, -118*(n+1))
            self.assertEqual(baseline.start+len(baseline.data), 38)
            for u, v in product((0, 1), repeat=2):
                row = seed(u, v, n)
                diff = [j for j in range(row.start, 38) if row[j] != baseline[j]]
                self.assertEqual(diff, [j for j, b in ((17, u), (18, v)) if b])

    def test_two_encoders_and_nested_prefixes(self):
        for u, v in product((0, 1), repeat=2):
            previous = ""
            for n in (0, 1, 4, 10):
                row = prefix(u, v, n)
                self.assertEqual(seed(u, v, n), row)
                self.assertTrue(row.data.endswith(previous))
                previous = row.data

    def test_entire_chain(self):
        for n in (0, 1, 2, 9, 20):
            for u, v in product((0, 1), repeat=2):
                steps = list(replay(u, v, n, True))
                s = (1 ^ u) & v
                self.assertEqual(len(steps), n+1)
                for k, step in enumerate(steps):
                    self.assertEqual(step.stage, k)
                    self.assertEqual(step.writes, (0, 1, 0, 1) if s else (0, 1, 0))
                    self.assertEqual((step.selector, step.command, step.result), (s, s, s))
                    self.assertEqual(step.read, 59+78*k+16*s)
                    self.assertEqual(step.tick, step.read+4)
                    self.assertEqual(step.site, -15-40*k+16*s)
                    self.assertEqual(step.after_flip, 1 ^ s if k < n else None)

    def test_physical_cells(self):
        for u, v in product((0, 1), repeat=2):
            row = seed(u, v, 2)
            events = list(replay(u, v, 2, True))
            rows = list(scalar(row, events[-1].tick))
            for e in events:
                _, start, data = rows[e.tick]
                self.assertEqual(data[e.site-start], e.result)
                _, cut, line = rows[e.read]
                pos = e.site-4-cut
                self.assertEqual(line[pos:pos+11], [e.command, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1])
                if e.after_flip is not None:
                    alt = scalar(row, e.tick+78, (e.tick, e.site))
                    for _, begin, cells in alt:
                        pass
                    self.assertEqual(cells[e.site-40-begin], e.after_flip)

    def test_invalid(self):
        for args in ((2, 0, 1), (0, -1, 2), (1, 0, -2)):
            with self.assertRaises(ValueError):
                seed(*args)


if __name__ == "__main__":
    unittest.main()
