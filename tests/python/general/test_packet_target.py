import itertools
import unittest

from research.general.packet_diagonal.packet_diagonal import passes, pair
from research.general.packet_target.packet_target import advance, encode, program, realize, relay, replay


class TargetTests(unittest.TestCase):
    def test_triples(self):
        for x, b, d in itertools.product((0, 1), repeat=3):
            event, = replay([(b, d)], x, commands=(1,))
            self.assertEqual(event.stored, d)
            self.assertEqual(event.computed, d ^ (x & b))
            self.assertEqual(event.incoming, event.computed)

    def test_both_physical_edits(self):
        for x, b, d in itertools.product((0, 1), repeat=3):
            u = d ^ (x & b)
            records = [(b, d), (1, 1)]
            for leg, z in (("before", 1-d), ("after", 1-u)):
                a, c = replay(records, x, commands=(2,), change=(0, leg, z))
                self.assertEqual(a.incoming, 1-u)
                self.assertEqual(c.x, 1-u)
                self.assertEqual(c.incoming, u)

    def test_persistent_change(self):
        records = program("1110101110")
        normal = list(replay(records, 0, commands=(1,)))
        trial = list(replay(records, 0, commands=(1,), change=(1, "after", 0)))
        self.assertEqual(normal[1].written, 1)
        for a, b in zip(normal[1:], trial[1:]):
            self.assertNotEqual(a.incoming, b.incoming)

    def test_linear_chain(self):
        records = program("111010111001001110")
        events = list(replay(records, 1, commands=(0, 2, 1, 3)))
        for a, b in zip(events, events[1:]):
            self.assertEqual(b.x, a.written)
            self.assertEqual(b.tick-a.tick, 330)
            self.assertEqual(b.site-a.site, -152)

    def test_exact_row(self):
        for i in range(3):
            records = list(program("101101"))
            m = 2+241*i+228
            rows = []
            for d in (0, 1):
                records[i] = (records[i][0], d)
                v = encode(records, 1, commands=(1,))
                row = advance(realize(v), 2+330*i+311)
                j = 2*len(v)-1-2*m
                self.assertEqual(pair(row, j), 2+d)
                rows.append(row)
            self.assertEqual(rows[0] ^ rows[1], 1 << j)

    def test_relay(self):
        self.assertEqual(len({relay(d) for d in range(4)}), 4)
        for x, b, d in itertools.product((0, 1), repeat=3):
            word = encode([(b, d)], x, commands=(2,))
            before = passes(word, 83)
            self.assertEqual(before[230], 2+d)
            after = passes(before, 1)
            self.assertEqual(after[230:243], relay(after[230]))
            self.assertEqual(after[230] & 1, d ^ (x & b))
            end = passes(after, 5)
            self.assertEqual(end[243], 2+(after[230] & 1))


if __name__ == "__main__":
    unittest.main()
