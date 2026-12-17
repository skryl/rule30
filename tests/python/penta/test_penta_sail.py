from itertools import islice, product
from unittest import TestCase, main
from unittest.mock import patch

from research.compass.tally.compass_tally import Board
from research.penta.sail.penta_sail import MATCH, Orbit, alarm, compile_row, date, fields, replay, scan, stamp, step
from research.general.rule30.rule30 import Program


class Sail(TestCase):
    def test_blind(self):
        for bit, word in enumerate(("10", "01")):
            orbit = Orbit(compile_row(word))
            with patch.object(Board, "distance", side_effect=AssertionError("tap table")):
                trace = list(islice(scan(MATCH, orbit), 422))
            self.assertEqual(trace[0].u, 0)
            self.assertEqual(len(trace), 422)
            self.assertEqual(trace[-2].sample.tick, 23021437375764445523395855817325149024)
            self.assertEqual(trace[-2].sample.ray, -39)
            self.assertEqual(trace[-2].sample.bit, bit)
            self.assertEqual(trace[-1].sample.bit, 1-bit)
            self.assertEqual(trace[-1].u - trace[-2].u, (1024, 3072)[bit])
            self.assertEqual(alarm(trace[-1].later), not bit)
            self.assertFalse(any(alarm(v.u) for v in trace))
            for a, b in zip(trace, trace[1:]):
                self.assertLess(a.u, b.u)
                self.assertEqual(a.later, b.u)
                if date(a.u) == date(b.u):
                    self.assertIn(a.sample.ray - b.sample.ray, (0, 1))
            if not bit:
                for b in (0, 1):
                    self.assertEqual(step(MATCH, trace[-1].later, b), trace[-1].later)

    def test_comparison(self):
        for table in product(("", "0", "1"), repeat=2):
            p = Program(table)
            for word in ("0", "1", "10", "01"):
                for batch in replay(word, p, 6):
                    t = date(batch[0].u)
                    self.assertEqual(stamp(t), batch[0].u)
                    for a, b in zip(batch[::2], batch[1::2]):
                        t1, h, j, d = fields(p, a.u)
                        self.assertEqual((t1, j, d), (t, -a.sample.ray-2, 0))
                        self.assertEqual(b.u - a.u, h*(1 + 2*a.sample.bit))

    def test_boundaries(self):
        for k in range(150):
            for t in (2**k-1, 2**k, 2**k+1):
                for residue in (0, 2**(2*max(t.bit_length()-1, 0)+20)-1):
                    self.assertEqual(date(stamp(t)-t+residue), t)


if __name__ == "__main__":
    main()
