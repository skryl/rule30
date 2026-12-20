"""Two successive timing writes and a third raw decision."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import quotient_roll as q


class QuotientRoll(unittest.TestCase):
    def test_certificate(self):
        q.certificate()

    def test_unclocked(self):
        _, clock, _ = q.charge.clocks()
        word = "".join(str(x & 1) for x in clock)
        for b, mark in enumerate(q.SIGNATURES):
            self.assertNotIn(mark, word+word[:14])
            t = 403+68*b
            self.assertEqual(mark, word[t-14:t]+"0")

    def test_order_and_second_edit(self):
        for n in range(7):
            for row in itertools.product("01", repeat=n+2):
                w = "".join(row)
                for flip in (False, True):
                    g = (w[1] == "1") ^ flip
                    result = w[2:]+("1" if w[0] == "1" else "")+("0" if g else "")
                    self.assertEqual(q.decode(n, q.end(w, flip)), result)
                self.assertEqual(abs(q.end(w)-q.end(w, True)), 1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_third_head(self):
        for w in ("110", "101"):
            for flip in (False, True):
                _, seen = q.replay(w, flip=flip)
                b, d, e = map(int, w)
                self.assertEqual(seen, list(map(str, (b, b, 1-d, d ^ flip, e, 1-e))))


if __name__ == "__main__":
    unittest.main()
