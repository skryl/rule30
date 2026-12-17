import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_lamp_filter.drum_east_lamp_filter import (FRONT, XNOR, XOR, adjust, boot, diagnostic, display, order, quiet,
                                  read, replay)
from research.drum.east_lamp_transducer.drum_east_lamp_transducer import step
from research.general.orbits.orbits import EXE


class FilterTests(unittest.TestCase):
    def test_all_masks(self):
        for mask in range(16):
            for i in range(4):
                state = i
                for instruction in boot(mask):
                    # Suppressed XOR and XNOR use the two constant controls.
                    gate = {quiet(6): 6, quiet(9): 9}.get(instruction, instruction)
                    state = step(gate, state)
                self.assertEqual(state, order(mask)[i])
                header = display(mask)
                a, b = divmod(state, 2)
                bits = ["0"]*125
                if isinstance(header, tuple):
                    bits[:45] = FRONT
                    bits[38+46] = str(header[1])
                    bits[38+76] = str(b)
                    bits[38+86] = str(a)
                elif header == 6:
                    bits[:45] = XOR
                    bits[38+76] = str(b)
                    bits[38+81] = str(a ^ b)
                elif header == 9:
                    bits[:45] = XNOR
                self.assertEqual(read("".join(bits)), bool(mask & (1 << i)))

    def test_transition_with_relabelling(self):
        for mask in range(16):
            gate = (12, 12, 6, 6, 9)[mask.bit_count()]
            for new in range(16):
                for table in range(256):
                    for d in (0, 1):
                        bits = adjust(mask, new, d, table)
                        for i, q in enumerate(order(mask)):
                            v = step(6 if not d else 9, step(gate, q))
                            self.assertEqual(bits >> (2*v) & 3, order(new)[table >> (2*i) & 3])

    def test_invalid(self):
        for mask in (-1, 16, None):
            with self.assertRaises(ValueError):
                order(mask)
        with self.assertRaises(ValueError):
            read("0"*124)
        with self.assertRaises(ValueError):
            replay("1", ((0, 0),), ())

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_all_ticks(self):
        result = replay("1", ((0, 0x1e),), (15,), a=0, b=1)
        self.assertEqual(result[1:], (196007, (101627,)))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_singleton_port(self):
        result = diagnostic("10", ((0, 0x1e),)*2, (4, 8), 1, a=0, b=1)
        self.assertEqual(result, ((190632, -87479), 196007, (True, False)))


if __name__ == "__main__":
    unittest.main()
