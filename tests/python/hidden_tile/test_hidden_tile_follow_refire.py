"""Check unmodified timing updates separately from a one-cell intervention."""

from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_refire import GATES, install, panels, trace


def table(state, word):
    return ["".join(f"{op:04b}"[2*state+int(c)] for op in range(16)) for c in word]


class SecondPhase(unittest.TestCase):
    def test_literal_inputs(self):
        for key, site in (("and", -171), ("or", -145), ("pivot", -133)):
            gate = GATES[key]
            idle = install(gate, 0, 0, "110")
            for a, b in product(range(2), repeat=2):
                row = install(gate, a, b, "110")
                self.assertEqual((row[13], row[site]), (a, b))
                self.assertEqual((row.left, row.right, row.start),
                                 (idle.left, idle.right, idle.start))
                diffs = [row.start+i for i, (x, y) in enumerate(zip(row.data, idle.data)) if x != y]
                self.assertEqual(diffs, ([site] if b else [])+([13] if a else []))

    def test_timing(self):
        for key, gate in GATES.items():
            for a, b in product(range(2), repeat=2):
                expected = (a & b) if key == "and" else (a | b)
                for flip in ([False, True] if key == "pivot" else [False]):
                    state = expected ^ flip
                    _, pivot, actual = trace(gate, a, b, "1010", flip=flip)
                    self.assertEqual(actual, [(78+17*a, "11", "00"),
                                              (gate.early+9+17*state, "11", "00")])
                    if key == "pivot":
                        self.assertEqual(pivot, str(expected))
                    self.assertEqual(panels(gate, a, b, "1010", flip=flip)[1], table(state, "1010"))

    def test_python_reference(self):
        gate = GATES["pivot"]
        for flip in (False, True):
            self.assertEqual(trace(gate, 1, 0, "001", "python", flip=flip)[1:],
                             ("1", [(95, "11", "00"), (231 if flip else 248, "11", "00")]))
            self.assertEqual(panels(gate, 1, 0, "001", "python", flip=flip)[1],
                             table(1-flip, "001"))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_late_panels(self):
        word = "1001011100000110"*16
        for a, b, flip in product(range(2), repeat=3):
            readings = panels(GATES["pivot"], a, b, word, flip=flip)[1]
            self.assertEqual(readings, table((a | b) ^ flip, word))


if __name__ == "__main__":
    unittest.main()
