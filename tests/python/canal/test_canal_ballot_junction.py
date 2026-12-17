import unittest
from itertools import product

from research.canal.ballot_junction.canal_ballot_junction import HEAD, MASKS, PATCH, PROGRAM, encode, replay, verify
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words
from research.watch_head_canal.poll.watch_head_canal_poll import LEFT, RIGHT


class BallotJunction(unittest.TestCase):
    def test_header_free_logic(self):
        verify()
        for x in range(8):
            for suffix in ("0", "1", "000101111101101"):
                row = Row(f"{x:03b}"[::-1], 1, LEFT, suffix)
                f = int(bool(x & 1) or x == 0)
                windows = [(14, -7, 1), (33, -15, 1), (53, -22, 1)]
                for u in (0, 1):
                    _, data = sample(row, windows, "python", flips=[(33, -15)]*u)
                    self.assertEqual(tuple(map(int, data)), (1-f, 1-f, f ^ u))

    def test_ordinary(self):
        natural = Row("", 1+533, LEFT, RIGHT)
        for bits in words(2):
            if len(bits) != 2:
                continue
            x = encode(bits)
            changes = [i for i in range(-30, 1000) if natural[533+i] != x[533+i]]
            self.assertEqual([i for i in changes if i > 2], list(PATCH))
            self.assertEqual((x[534], x[535]), (1-int(bits[0]), int(bits[1])))
            trace = replay(bits, rounds=17, backend="python")
            self.assertEqual(trace.flips, ())
            self.assertEqual([w for _, w in trace.commands],
                             [w for _, w in PROGRAM.states(bits+"1", 59)])
            self.assertEqual(trace.empty, 11 if bits == "11" else None)
            self.assertEqual(trace.ack, None if bits == "11" else 1685)

    def test_all_front_masks_and_tails(self):
        for bits, mask, tail in product(("00", "01", "10", "11"), MASKS,
                                        (None, "0", "1", "00110101111101")):
            with self.subTest(bits=bits, mask=mask, east=tail):
                z = replay(bits, mask, east=tail, backend="python")
                e, u, v = map(int, mask)
                b = int(bits == "11")
                self.assertEqual(z.generated, (b, b ^ e, 1-b ^ e ^ u))
                self.assertEqual(z.empty, 11 if b ^ e ^ u ^ v else None)
                self.assertEqual(len(z.flips), sum(map(int, mask)))
                self.assertEqual(z.contact, None if z.empty else 1677)
                self.assertEqual(z.inlets, () if z.empty else (HEAD,)*4)

    def test_serial_reuse(self):
        for bits, early in (("11", "100"), ("00", "011"), ("01", "000")):
            for prefix, final in product(words(3), ("00", "11", "10", "01")):
                z = replay(bits, early, prefix, final, backend="python")
                alive = final[0] == final[1]
                self.assertEqual(z.empty, None if alive else 17+3*len(prefix))
                self.assertEqual(z.ack, 1685 if alive else None)
                self.assertEqual(z.contact, 1677 if alive else None)

    def test_one_late_flip(self):
        for final, date, site in (("10", 549, 26), ("01", 569, 19)):
            n = 17
            z = replay("10", prefix="0"*n, final=final, distance=3)
            self.assertEqual(z.flips, ((date+258*n, 533*3-205-82*n+site),))
            self.assertEqual(z.empty, 17+3*n)
            self.assertIsNone(z.ack)

    def test_outside_interface(self):
        for args in (("11", "000", "1"), ("00", "111"), ("10", "000", "00000")):
            with self.assertRaises(ValueError):
                replay(*args)


if __name__ == "__main__":
    unittest.main()
