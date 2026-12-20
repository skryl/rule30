"""A generated singleton append, exact first departure and next logical head."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import quotient_charge as q


class QuotientCharge(unittest.TestCase):
    def test_certificates(self):
        q.certificates()

    def test_source_and_geometry(self):
        for n in range(8):
            dims = set()
            for row in itertools.product("01", repeat=n+1):
                w = "".join(row)
                bits = q.data(w)
                dims.add((q.pace.width(bits), q.pace.age(bits), tuple(k for k, _ in bits)))
                charge = q.pace.delay(bits)
                self.assertEqual(charge, int(w[0])+32*int(w[:0:-1] or "0", 2))
                self.assertEqual(q.decode(n, q.end(w)), w[1:]+("1" if w[0] == "1" else ""))
                if w[0] == "1":
                    u = "0"+w[1:]
                    self.assertEqual(q.pace.contact(bits), q.pace.contact(q.data(u)))
                    self.assertEqual(q.end(w)-q.end(w, True), 68)
                    self.assertEqual(q.end(u), q.end(w, True))
                    self.assertEqual(q.decode(n, q.end(w, True)), w[1:])
            self.assertEqual(len(dims), 1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full-orbit replay")
    def test_full_board(self):
        for w in ("00", "01", "10", "11", "110"):
            _, result = q.replay(w)
            d = int(w[1])
            self.assertEqual(result, [w[0], w[0], "01111100", w[1], str(1-d)])
        _, cleared = q.replay("110", clear=True)
        self.assertEqual(cleared, ["1", "0", "01111100", "1", "0"])


if __name__ == "__main__":
    unittest.main()
