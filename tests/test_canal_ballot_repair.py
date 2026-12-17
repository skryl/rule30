import unittest
from itertools import product

from research.canal.ballot_repair.canal_ballot_repair import HEAD, PROGRAM, encode, position, replay, verify
from research.general.rule30.rule30 import words


class BallotRepair(unittest.TestCase):
    def test_boundaries(self):
        verify()

    def test_two_seeds(self):
        x, y = encode(0), encode(1)
        self.assertEqual([j for j in range(-533, 1800) if x[j] != y[j]], [533+52])
        for p in (0, 1):
            trace = replay(p, rounds=20, backend="python")
            expected = PROGRAM.states(str(p)+"11", 68)
            self.assertEqual([t for _, t in trace.commands], [t for _, t in expected])
            self.assertEqual(trace.empty, 11 if p else None)
            self.assertEqual(trace.ack, None if p else 1906)
            self.assertEqual(trace.flips, ())

    def test_all_prefixes_to_four(self):
        for prefix, flag in product(words(4), ("00", "10", "01", "11")):
            with self.subTest(prefix=prefix, flag=flag):
                result = replay(0, prefix, flag, rounds=7, backend="python")
                n, u, v = len(prefix), int(flag[0]), int(flag[1])
                self.assertEqual(result.inlets, (HEAD,)*(n+1 if u != v else 7))
                self.assertEqual(result.probes[n], (0, 1-u))
                self.assertEqual(result.empty, 11+3*n if u != v else None)
                self.assertEqual(result.contact, 1898 if u == v else None)
                self.assertEqual(result.ack, 1906 if u == v else None)
                self.assertEqual(len(result.flips), 2*prefix.count("1")+u+v)

    def test_ordinary_then_one_late_change(self):
        n, distance = 24, 4
        t, j = position(distance, n)
        for mask, flip in (("10", (t, j+26)), ("01", (t+20, j+19))):
            q = replay(0, "0"*n, mask, distance)
            self.assertEqual(q.flips, (flip,))
            self.assertEqual(q.empty, 83)
            self.assertEqual(q.commands[-1], (t+96, ""))
            self.assertIsNone(q.ack)

    def test_unrestricted_east(self):
        for tail in ("0", "1", "0000101101011111101"):
            a = replay(0, "1"*11, "11", 2, 18, east=tail)
            self.assertEqual(a.ack, 3583)
            self.assertEqual(a.inlets, (HEAD,)*18)
            self.assertIsNone(replay(0, "1"*11, "10", 2, east=tail).ack)
            self.assertEqual(replay(1, east=tail).empty, 11)

    def test_bad_parameters(self):
        for args in ((1, "1"), (1, "", "10"), (0, "00000"), (0, "", "12"), (2,)):
            with self.assertRaises(ValueError):
                replay(*args)


if __name__ == "__main__":
    unittest.main()
