import itertools
import unittest

from research.general.tapped_flow.tapped_flow import Orbit, inspect


def bits(n):
    return itertools.product(range(2), repeat=n)


def stream(events):
    return tuple(v for e in events for v in (e.decision.active, e.decision.delayed))


class FlowTests(unittest.TestCase):
    def test_all_track_types(self):
        for a, b, c, d, e, f, g in bits(7):
            def sample(k):
                return (a ^ (k & 1), (b, c)[k % 2] ^ (k // 2 % 2),
                        (d, e, f, g)[k % 4] ^ (k // 4 % 2))

            configs = set()
            for shift in range(8):
                u = inspect([sample(shift+i) for i in range(11)])
                configs.add((u.stride, u.base))
                x, y, z = sample(shift+u.wait)
                self.assertEqual((x, y), (sample(shift)[0], u.base))
                self.assertEqual(sample(shift+u.cost)[1:], (y ^ x, z ^ (1-x)))
            self.assertEqual(len(configs), 1)

    def test_literals(self):
        o = Orbit(3)
        pairs = {}
        for w in bits(6):
            k = o.data(w)
            pairs[w] = stream(o.walk(k))
        for i in range(7):
            mapping = {(a[:i], b[:i]) for a, b in pairs.items()}
            self.assertEqual(len(mapping), 2**i)
            self.assertEqual(len({b for _, b in mapping}), 2**i)

    def test_synchronized(self):
        o = Orbit(4)
        pairs = {}
        for w in bits(4):
            k = o.place(w)
            events = o.walk(k)
            y = tuple(e.decision.active for e in events)
            pairs[w] = y
            self.assertEqual(o.place(y, program=True), k)
            self.assertEqual(tuple(e.end-k for e in events), (23, 115, 483, 1955))
        for i in range(5):
            mapping = {(a[:i], b[:i]) for a, b in pairs.items()}
            self.assertEqual(len(mapping), 2**i)
            self.assertEqual(len({b for _, b in mapping}), 2**i)

    def test_program_rounds(self):
        o = Orbit(4)
        for w in bits(2):
            k = o.place(w, program=True)
            records = []
            for m in range(32):
                events = o.round(k, 2, m)
                self.assertEqual(tuple(e.decision.active for e in events[:2]), w)
                self.assertLess(events[2].end, k+35*4**2*(m+1))
                records.append((o.bits(events[0].start)[4:8], stream(events[2:])))
            for i in range(5):
                self.assertEqual(len({(a[:i], b[:i]) for a, b in records}), 2**i)
                self.assertEqual(len({b[:i] for _, b in records}), 2**i)
                for m, (a, b) in enumerate(records[:-2**i]):
                    c, d = records[m+2**i]
                    self.assertEqual((a[:i], b[:i]), (c[:i], d[:i]))
                    if i < 4:
                        self.assertNotEqual(a[i], c[i])
                        self.assertNotEqual(b[i], d[i])

    def test_single_raw_edit(self):
        board = Orbit(3)
        self.assertEqual(board.place((1, 1)), 0)
        e = board.walk(0)[1]
        edits, alt, normal, changed = board.diagnostic(e)
        self.assertEqual(edits, [-4])
        self.assertEqual((e.final, alt), ((1, 0, 1), (0, 1, 0)))
        self.assertEqual((normal.decision.active, changed.decision.active), (1, 0))


if __name__ == "__main__":
    unittest.main()
