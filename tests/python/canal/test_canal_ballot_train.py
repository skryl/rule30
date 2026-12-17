import unittest
from itertools import product

from research.canal.ballot_gate.canal_ballot_gate import PROGRAM, encode
from research.canal.ballot_train.canal_ballot_train import WORD, replay, verify
from research.general.orbits.orbits import sample


class BallotTrain(unittest.TestCase):
    def test_projections(self):
        verify()

    def test_same_late_ports(self):
        for distance, bits, edits in product((1, 2), ("00", "01", "10", "11"),
                                              ("00", "10", "01")):
            with self.subTest(n=distance, bits=bits, edits=edits):
                result = replay(bits, distance, edits, steps=41, backend="python")
                flag = int(bits == "11")
                before_nine = flag ^ int(edits[0])
                positive = before_nine ^ int(edits[1])
                self.assertEqual(result.probes, (flag, before_nine))
                self.assertEqual(result.commands[8], (1677*distance+63,
                                                       "01" if before_nine else "1"))
                self.assertEqual(result.commands[9], (1677*distance+86,
                                                       "1" if positive else "01"))
                self.assertEqual(result.alarm, 229+1677*distance if positive else None)
                self.assertEqual(result.contact, 221+1677*distance if positive else None)
                if edits == "00":
                    self.assertEqual([w for _, w in result.commands],
                                     [w for _, w in PROGRAM.states(bits+"1", 41)])

    def test_long_ordinary(self):
        trace = replay("11", 6)
        self.assertEqual(trace.words, (WORD,)*77)
        self.assertEqual(trace.alarm, 10291)
        self.assertEqual(replay("11", 6, "10").alarm, None)

    def test_double_edit_is_distinct(self):
        # A second flip restores the bit at 86, but delivery can fail.
        lead = 1677
        _, values = sample(encode("11", 1), [(lead+86, 44, 1), (lead+221, 0, 2)],
                           "python", flips=[(lead+63, 50), (lead+86, 44)])
        self.assertEqual(values, ["0", "00"])  # first value precedes the second edit
        with self.assertRaises(ValueError):
            replay("11", 1, "11")

    def test_distance(self):
        with self.assertRaises(ValueError):
            replay("01", 0)


if __name__ == "__main__":
    unittest.main()
