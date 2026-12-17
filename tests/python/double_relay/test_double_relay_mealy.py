"""A fixed column must report the exact live register and Boolean stream."""
from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.mealy.double_relay_mealy import PERIOD, Instruction, frames, install, observe, output
from research.general.orbits.orbits import EXE


class Code(unittest.TestCase):
    def test_all_truth_tables(self):
        for mask in range(16):
            emit = f"{mask:04b}"
            for move in product(range(1, 5), repeat=4):
                identity, encode, restore = Instruction(emit, move).commands()
                for x in range(1, 5):
                    y = encode[x]
                    self.assertEqual(identity[x], x)
                    self.assertNotEqual(x, y)
                    self.assertEqual(output(x, y), int(emit[x-1]))
                    self.assertEqual(restore[y], move[x-1])

    def test_crossing_boundaries(self):
        for x, y, z, w in product(range(5), repeat=4):
            if x == y or z == w:
                continue
            for t in (0, 527):
                hits = [(t+i*PERIOD, q) for i, q in enumerate((x, x, y, z, z, w))]
                self.assertEqual(list(frames(hits)),
                                 [(t+2*PERIOD, x, output(x, y)), (t+5*PERIOD, z, output(z, w))])
        self.assertEqual(list(frames([(5, 2), (5+PERIOD, 2), (6+2*PERIOD, 4)])), [])

    def test_bad_input(self):
        for bits, move in (("111", (1,)*4), ("11!1", (2,)*4), ("1111", (0,)*4), ("0000", (3,))):
            with self.assertRaises(ValueError):
                Instruction(bits, move)
        for state in (0, 1, 5):
            with self.assertRaises(ValueError):
                install([], state)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_cycle(self):
        steps = [Instruction(f"{i:04b}", (2, 3, 4, 1)) for i in (0, 1, 2, 3)]
        part = install(steps, 2)
        for edit, labels, bits in ((None, "2341", "0000"), (0, "1234", "0011"), (3, "2342", "0000")):
            self.assertEqual(observe(part, edit=edit), [
                (19201+19698*i, int(q), int(b)) for i, (q, b) in enumerate(zip(labels, bits))])

    def test_noninjective_transition(self):
        steps = [Instruction("0001", (4, 4, 3, 3)), Instruction("1111", (3,)*4),
                 Instruction("0000", (4,)*4)]
        part = install(steps, 1)
        self.assertEqual(observe(part), [(19201, 1, 0), (38899, 4, 1), (58597, 3, 0)])
        self.assertEqual(observe(part, edit=0), [(19201, 2, 0), (38899, 4, 1), (58597, 3, 0)])


if __name__ == "__main__":
    unittest.main()
