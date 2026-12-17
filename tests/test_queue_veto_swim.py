import unittest

from research.general.orbits.orbits import EXE
from research.queue_veto.swim.queue_veto_swim import compare


class Swim(unittest.TestCase):
    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the million-tick replay")
    def test_recomputed_commands(self):
        expected = [
            ([204801, 974849, 1105921], [200705, 954369, 1085441]),
            ([200705, 970753, 1101825], [208897, 929793, 1060865]),
        ]
        for bit, dates in enumerate(expected):
            for i, (_, records, count) in enumerate(compare(bit)):
                self.assertEqual(count, 24)
                self.assertEqual([u[1] for u in records[6:]], dates[i])
                self.assertEqual([u[3] for u in records], [1, 0, 1, 1, 1, 1, 1, 0, bit ^ i])
                self.assertEqual(records[-1][4], "11" if bit ^ i else "")
                self.assertTrue(all(k < e for k, _, e, _, _ in records))


if __name__ == "__main__":
    unittest.main()
