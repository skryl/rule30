"""Three clock-free local write markers and a generated fourth head."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import quotient_triple as t


class QuotientTriple(unittest.TestCase):
    def test_certificate(self):
        t.certificate()

    def test_signature(self):
        _, clock, _ = t.clocks()
        sequence = "".join(str(x >> 1) for x in clock)
        for b, sign in enumerate(t.SIGNS):
            self.assertNotIn(sign, sequence+sequence[:9])
            r = 180+68*b
            self.assertEqual(sequence[r-9:r]+str(1-b), sign)

    def test_three_writes(self):
        for n in range(6):
            for row in itertools.product("01", repeat=n+3):
                w = "".join(row)
                for flip in (False, True):
                    b, d, e = map(int, w[:3])
                    v = t.stamps(w, flip)[-1]
                    result = w[3:]+"1"*b+"0"*d+"1"*(e ^ flip)
                    self.assertEqual(t.decode(n, v), result)
                self.assertEqual(abs(t.stamps(w)[-1]-t.stamps(w, True)[-1]), 2)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the full replay")
    def test_fourth_head(self):
        for w in ("1101", "0010"):
            for flip in (False, True):
                _, seen = t.replay(w, flip=flip)
                b, d, e, f = map(int, w)
                self.assertEqual(seen, list(map(str, (b, 1-b, 1-d, e, 1-e, f))))


if __name__ == "__main__":
    unittest.main()
