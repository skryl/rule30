"""Four consecutive instructions on raw neighboring operands."""

from itertools import product
import unittest

from research.general.lamp_stop import (
    octave_rank_literal as literal,
    octave_rank_literal_replay as live,
)


class Literal(unittest.TestCase):
    def test_certificate(self):
        self.assertEqual(literal.lean(), literal.CHECK.read_text())
        self.assertEqual(len(list(literal.live())), 32)

    def test_forced_triples(self):
        for w, d, f in product((0, 1), repeat=3):
            initial = live.Row(f"{w}{d}{f}1")
            _, (first, second) = live.sample(initial, [(1, 1, 3), (2, 2, 1)], "auto")
            self.assertEqual(first, f"{w ^ (d | f)}{1-d}{1-f}")
            self.assertEqual(int(second), 1 ^ w ^ d ^ f)

    def test_chain(self):
        seen = set()
        for a, d, v, w, change in product((0, 1), repeat=5):
            row = live.local(a, d, v, w, flip=change)
            e = a ^ change
            self.assertEqual(row.first, f"{w}{d}{1 ^ e ^ v}1")
            self.assertEqual(row.next[-1], "1")
            self.assertEqual(row.parity, w ^ e ^ d ^ v)
            self.assertEqual(row.answer, w ^ int(not v and e == d))
            seen.add(row.next)
        self.assertEqual(len(seen), 8)

    @unittest.skipUnless(live.EXE.is_file(), "build orbit_fast")
    def test_whole(self):
        trace = live.whole(1)
        self.assertEqual(trace.contact, 1044626)
        self.assertEqual((trace.first, trace.next, trace.answer), ("1011", "1011", 1))


if __name__ == "__main__":
    unittest.main()
