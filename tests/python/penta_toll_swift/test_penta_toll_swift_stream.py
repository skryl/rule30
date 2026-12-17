import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.penta_toll_swift.stream.penta_toll_swift_stream import (
    advance, batches, digits, lag, packed, seed, transfer,
)


class StreamTests(unittest.TestCase):
    def test_literal(self):
        for w in ("", "1", "010101", "1000001"):
            row = seed(w)
            self.assertEqual("".join(str(row[-i]) for i in range(len(w))), w)
            self.assertEqual([row[i] for i in (1, 2, 3, 4, -len(w))], [0, 0, 1, 0, 0])
        for n in range(80):
            self.assertIn(lag(n), range(n, n+4))
            self.assertEqual(lag(n) % 4, 1)

    def test_full_cone(self):
        for w in ("", "011", "100101", "101110101001"):
            trajectory = tuple(batches(w, 7, 8))
            requests = []
            for b in trajectory:
                requests.append((b.site, b.site-1, 3))
                requests.extend((b.site+k, b.site, 1) for k in range(7))
            values = iter(sample(seed(w), requests, "python")[1])
            for b in trajectory:
                bits = next(values)
                self.assertEqual(b.phase, int(bits[2]))
                self.assertEqual(b.adjacent, int(bits[:2], 2))
                self.assertEqual(b.slots, "".join(next(values) for _ in range(7)))

    def test_capacity_and_count(self):
        for n in range(2, 8):
            states = [set() for _ in range(9)]
            for word in product("01", repeat=n):
                seq = list(batches("".join(word), n, 9))
                initial = int(seq[0].slots[:2][::-1], 2)
                for m, b in enumerate(seq):
                    states[m].add(b.slots)
                    self.assertEqual(b.phase, m % 2)
                    if not m % 2:
                        self.assertEqual(int(b.slots[:2][::-1], 2), (initial+m//2) % 4)
                        self.assertEqual(b.adjacent, (seq[0].adjacent-m//2) % 4)
            self.assertEqual([len(s) for s in states], [2**n]*9)
        self.assertEqual(advance(0, 2, 4), 0)
        self.assertNotEqual(advance(packed("", 4), 2, 4) >> 3, 0)

    def test_digits(self):
        for w in ("", "1", "00111", "1000100"):
            offsets, states = digits(w, 6)
            self.assertEqual(offsets[:2], (0, 1))
            self.assertEqual(len(set(states)), 64)
            for i in range(6):
                for j, s in enumerate(states):
                    new = states[(j+2**i) % 64]
                    self.assertEqual(s[:i], new[:i])
                    self.assertNotEqual(s[i], new[i])

    def test_echo_on_full_cone(self):
        r = transfer("", 1, 1, direct=True)
        self.assertEqual((r.batch, r.site, r.tick), (13, 65, 66))
        self.assertEqual(r.echo, ((1, "11", "01"),))
        self.assertEqual(r.higher, ((3, 64),))
        requests = [(r.tick, r.site-2, 4), (r.tick+1, r.site-1, 2), (r.tick+2, r.site, 1),
                    (323, 320, 1), (r.tick+5*r.period+1, r.site+5*r.period-1, 2)]
        for change, expected in ((None, ["0011", "11", "0", "1", "11"]),
                                 ((r.tick, r.site), ["0011", "01", "1", "0", "01"])):
            self.assertEqual(sample(seed(""), requests, "python", flip=change)[1], expected)

    def test_feedback(self):
        result = transfer("101", 6, 2, direct=True)
        self.assertEqual(result, transfer("101", 6, 2))
        self.assertEqual((result.width, result.lag, result.batch), (11, 13, 1260))
        self.assertEqual(result.higher, ((8, 5671), (10, 1890)))
        self.assertEqual(result.echo, ((1, "11", "01"), (2, "10", "11"), (3, "01", "10")))
        self.assertEqual(len(transfer("", 23, 12).higher), 12)

    def test_gate(self):
        for cells in product("01", repeat=5):
            row = Row("".join(cells), -2)
            req = [(1, 1, 1), (2, 0, 1)]
            east, same = sample(row, req, "python")[1]
            after = sample(row, req, "python", flip=(0, 0))[1][1]
            self.assertEqual(same != after, east != cells[2])

    def test_invalid(self):
        for action in (lambda: packed("12", 2), lambda: tuple(batches("", 1, 1)),
                       lambda: advance(1, -1, 3), lambda: digits("", 0),
                       lambda: transfer("1", 0, 2), lambda: transfer("", 2, 1),
                       lambda: transfer("", 1, 0)):
            with self.assertRaises(ValueError):
                action()


if __name__ == "__main__":
    unittest.main()
