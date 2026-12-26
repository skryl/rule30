"""Independently exhaust the four truth-table inputs and arbitrary unused suffix."""
from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_binary as binary

AVAILABLE = all((binary.transfer.wave.REPO_ROOT / name).is_file()
                for name in ("preload_fast", "orbit_fast"))


def front(line):
    return line ^ ((line >> 1) | (line >> 2))


class BinaryTests(unittest.TestCase):
    def test_loader(self):
        for b, w, suffix in product(range(2), range(2), range(32)):
            strip = 3+8*b+16*suffix
            for pair in binary.load(w):
                strip = front(4*strip+pair) & 511
            self.assertEqual(strip, 19+104*b+256*w)

    def test_functions(self):
        self.assertEqual(len(set(binary.HEADERS)), 16)
        for mode, header in enumerate(binary.HEADERS):
            self.assertEqual(len(header), 13)
            paths = set()
            for b, w, k, u, v in product(range(2), repeat=5):
                cells = binary.chain.state(header+f"110{b}1{b}{b}0{w}00")
                line = front(cells)
                self.assertEqual((line >> 19) & 1, b ^ w)
                line = (line & ((1 << 19)-1)) | ((k+2*u+4*v) << 19)
                trace = []
                for _ in range(9):
                    trace.append(line & 3)
                    line = front(line)
                self.assertEqual(line & 15, 3+8*binary.apply(mode, b, b ^ k))
                paths.add(tuple(trace))
            self.assertEqual(len(paths), 1)

    def test_invalid(self):
        for plan, args in (("", ""), ("e7", "10x"), ("a", "2"), ("u", "0")):
            with self.assertRaises(ValueError):
                binary.verify(plan, args)

    @unittest.skipUnless(AVAILABLE, "make preload_fast orbit_fast")
    def test_launch(self):
        out = binary.verify(rounds=4)
        self.assertEqual((out.start, out.end), (36985, 37065))
        self.assertEqual(out.outputs, ("0001", "1110", "1110", "0001"))
        self.assertEqual(out.stored, "0001")


if __name__ == "__main__":
    unittest.main()
