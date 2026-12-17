from unittest import TestCase

from research.copper.lyre.copper_lyre import FLAG, HIGH, LOW, encode, padding, replay, run_pass, schedule
from research.general.rule30.rule30 import words


class TestLyre(TestCase):
    def test_writes(self):
        self.assertEqual(run_pass(LOW+HIGH+FLAG)[1], LOW+FLAG*3)
        for w in words(5):
            if w:
                _, tape = run_pass("".join(HIGH if b == "1" else LOW for b in w))
                for k in range(4):
                    expected = "".join(FLAG*(1 << k) if b == "1" else LOW for b in w)
                    self.assertEqual(tape, expected)
                    _, tape = run_pass(tape)

    def test_one_pin(self):
        for long in (False, True):
            for w in words(3):
                data = encode(w, long)
                for j, b in enumerate(w):
                    z = w[:j]+("1" if b == "0" else "0")+w[j+1:]
                    other = encode(z, long)
                    self.assertEqual((data.start, data.left, data.right),
                                     (other.start, other.left, other.right))
                    delta = [i for i, (x, y) in enumerate(zip(data.data, other.data, strict=True))
                             if x != y]
                    self.assertEqual(delta, [858*(padding(len(w), long)+j+1)])

    def test_many_passes(self):
        flags = [a for a in schedule("011", True) if a.head == FLAG]
        self.assertEqual([a.blocks for a in flags], [4, 7, 12, 21])
        self.assertEqual([a.lane for a in flags], [21, 18, 13, 4])
        self.assertEqual(2*(flags[0].site-flags[-1].site), flags[-1].tick-flags[0].tick)

    def test_literal(self):
        for w in words(2):
            r = replay(w, diagnostic=True)
            self.assertEqual(r.cuts, 2 if "1" in w else 0)
        self.assertEqual(replay("01", backend="python", diagnostic=True).first, 11490)

    def test_long(self):
        a = replay("11", long=True, diagnostic=True)
        self.assertEqual((a.first, a.cuts), (16638, 3))
        self.assertIsNone(replay("00", long=True).first)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            encode("102")
        with self.assertRaises(ValueError):
            run_pass("0110")
