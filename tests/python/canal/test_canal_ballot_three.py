import unittest
from itertools import product

from research.canal.ballot_gate.canal_ballot_gate import PROGRAM
from research.canal.ballot_three.canal_ballot_three import replay


class BallotThree(unittest.TestCase):
    def test_all_thirty_two_histories(self):
        for n, bits, mask in product((1, 2), ("00", "01", "10", "11"), range(8)):
            switches = f"{mask:03b}"
            with self.subTest(n=n, bits=bits, switches=switches):
                trace = replay(bits, n, switches, steps=41, backend="python")
                f = int(bits == "11")
                u, v, w = map(int, switches)
                p, q, r = f ^ u, f ^ u ^ v, f ^ u ^ v ^ w
                lead = 1677*n
                self.assertEqual(trace.before, (f, 1-p, q))
                self.assertEqual(trace.after, (p, 1-q, r))
                self.assertEqual(trace.commands[8:11],
                                 ((lead+63, "01" if p else "1"),
                                  (lead+125, "1" if q else "01"),
                                  (lead+145, "0" if r else "1")))
                self.assertEqual(trace.contact, lead+221 if r else None)
                self.assertEqual(trace.alarm, lead+229 if r else None)
                self.assertEqual(len(trace.commands), 12 if r else 42)
                if not mask:
                    self.assertEqual([word for _, word in trace.commands],
                                     [word for _, word in PROGRAM.states(bits+"1", 41)])

    def test_restore_and_cancel(self):
        for edits in ("110", "101", "011"):
            self.assertEqual(replay("11", 6, edits).alarm, 10291)
            self.assertIsNone(replay("00", 6, edits).alarm)
        self.assertIsNone(replay("11", 6, "111").alarm)
        self.assertEqual(replay("00", 6, "111").alarm, 10291)

    def test_parameters(self):
        for args in (("11", 0), ("11", 1, "10"), ("11", 1, "010", 10)):
            with self.assertRaises(ValueError):
                replay(*args)


if __name__ == "__main__":
    unittest.main()
