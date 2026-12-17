import unittest
from itertools import product

from research.general.orbits.orbits import EXE
from research.queue_veto.surf.queue_veto_surf import PAIRS, board, body, direct, program, replay


class Surf(unittest.TestCase):
    def test_installation(self):
        words = ["", "0", "1", "00", "10", "01", "11"]
        rows = set()
        for bits in words:
            self.assertEqual(len(body(bits)), 4*len(bits)+2)
            app = program(0, 1, bits)[3]
            self.assertEqual(app.count("1")-app.count("0"), 2)
            banks = set()
            for a, b in PAIRS:
                x = board(a, b, bits)
                rows.add(x.data)
                banks.add(x.data[440:])
                self.assertEqual((x[36], x[26]), (a, b))
                self.assertEqual(x.data[40:440], "0"*400)
            self.assertEqual(len(banks), 1)
        self.assertEqual(len(rows), 4*len(words))

    def test_ordinary_and_intervened(self):
        expected = [244, None, 332, 332, None, 420, 354, 354,
                    200, 200, 222, None, 354, 354, None, 200]
        for bit in ("0", "1"):
            self.assertEqual([replay(a, b, bit, i, j)[1]
                              for (a, b), (i, j) in product(PAIRS, PAIRS)], expected)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the full million-tick replay")
    def test_full_readback(self):
        self.assertEqual(direct(0)[1:], ([(28673, 29128), (1105921, 1106376)], 24))
        self.assertEqual(direct(1)[1:], ([(28673, 29126), (1101825, 1102278)], 24))


if __name__ == "__main__":
    unittest.main()
