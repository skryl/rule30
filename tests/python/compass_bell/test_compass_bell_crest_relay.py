"""Finite comparisons of the unbounded Crest detector and its receiving pin."""
import unittest

from research.compass_bell.crest_relay import compass_bell_crest_relay as r
from research.general.orbits.orbits import sample


class RelayTest(unittest.TestCase):
    def test_patch(self):
        for n in range(1, 6):
            quiet = r.board(r.tape("0"+"1"*(n-1), "1"))
            self.assertEqual((len(quiet.left), quiet.start, len(quiet.data), quiet.right),
                             (143, 9, 1435+1606*n, "0"))
            self.assertEqual(quiet[r.end(n)], 1)
            self.assertEqual("".join(str(quiet[r.cap(n)+i]) for i in range(8)), "00001101")
            for w in r.words(n):
                self.assertTrue(r.family(w))
                x = r.board(w)
                changed = [i+9 for i, (a, b) in enumerate(zip(quiet.data, x.data)) if a != b]
                expected = [r.anchor(n+j)+12+(j > 0) for j, b in enumerate(w[::3])
                            if (b == "1") == (j == 0)]
                self.assertEqual(changed, expected)

    def test_commands(self):
        for n in range(1, 4):
            runs = [r.replay(w, True, "python") for w in r.words(n)]
            self.assertEqual(sum(s.first_mark is None for s in runs), 1)
            self.assertEqual({s.first_mark for s in runs if s.first_mark is not None},
                             {3*(n+i)+1 for i in range(n+1)})
            for s in runs:
                if s.first_mark is None:
                    self.assertIsNone(s.first_alarm)
                    self.assertEqual(s.first_after_change, r.probe(2*n)+18)
                else:
                    self.assertEqual(s.first_alarm, s.changed_at+18)
                    self.assertEqual(s.first_mark, 3*(s.marks_checked-1)+1)

    def test_terminal(self):
        yes = r.replay(r.tape("0111", "0"), True, "python")
        no = r.replay(r.tape("0111", "1"), True, "python")
        self.assertEqual((yes.first_mark, yes.first_alarm, yes.changed_at, yes.first_after_change),
                         (25, 2328, 2310, 2339))
        self.assertEqual((no.first_mark, no.first_alarm, no.changed_at, no.first_after_change),
                         (None, None, 2310, 2328))

    def test_domain(self):
        for w in ("", "0", "1", "101", "0101", "00110"):
            self.assertFalse(r.family(w))
            with self.assertRaises(ValueError):
                r.replay(w)
        self.assertEqual(r.board("0101"), r.board("0011"))
        _, samples = sample(r.board(""), [(j, -2, 4) for j in range(501)], "python")
        self.assertNotIn("0011", samples)
        for b, c in (("", "1"), ("11", "00"), ("12", "1")):
            with self.assertRaises(ValueError):
                r.tape(b, c)


if __name__ == "__main__":
    unittest.main()
