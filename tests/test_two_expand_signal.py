import itertools
import re
import unittest
from pathlib import Path

from research.two.expand import two_expand as arithmetic
from research.two.expand_signal import two_expand_signal as sig


class StationaryTest(unittest.TestCase):
    def test_literal_words(self):
        path = Path(__file__).resolve().parents[1] / "Rule30/TwoExpandSignalWords.lean"
        triples = re.findall(r"\| (\.[a-z,.]+) => (0x[0-9a-f]+)", path.read_text())
        self.assertEqual(len(triples), 27)
        for names, value in triples:
            code = "".join(name[1].upper() for name in names.split(","))
            self.assertEqual(sig.window(code), int(f"{int(value, 16):0384b}"[::-1], 2))

    def test_light_cones(self):
        for code in ["", "SHHFSHH", "SFHFFH", "FFHFSFFH"]:
            self.assertEqual(sig.raw(code), sig.segmented(code))
        self.assertEqual(sig.raw("SFHFFH"), [177, 710])

    def test_short_words(self):
        for symbols in itertools.product("HFS", repeat=4):
            value = 1
            t = 0
            expected = []
            for a, b in zip(symbols, symbols[1:] + ("H",)):
                if a == "F" and b == "H" and value:
                    expected.append(t)
                value = {"H": value, "F": 1-value, "S": 1}[a]
                t += 179 if a == "H" else 177
            self.assertEqual(sig.segmented("".join(symbols)), expected)

    def test_all_gains(self):
        for n in range(1, 5):
            for kind in (*sig.PERIOD, "halt"):
                code = sig.program(kind, n)
                new = arithmetic.tick([arithmetic.Order(kind)], 0, n)[1]
                self.assertEqual(sig.segmented(code), [sig.SCALE * (new-n)])
                if kind != "halt":
                    self.assertEqual(sig.duration(code), sig.SCALE * n + 535)

    def test_one_cell(self):
        for kind, n in [("even", 2), ("even", 3), ("triple", 3), ("triple", 2), ("double", 1)]:
            code = sig.program(kind, n)
            first = code.index("H") - 1
            a = 177 * first
            b = sig.SCALE * n
            early = sig.segmented(code) == [a]
            command = first - (2 if early else 1)
            self.assertEqual(sig.segmented(code, command), [b if early else a])
        with self.assertRaises(ValueError):
            sig.segmented("H", 0)

    def test_invalid(self):
        for n in (0, -1):
            with self.assertRaises(ValueError):
                sig.program("even", n)


if __name__ == "__main__":
    unittest.main()
