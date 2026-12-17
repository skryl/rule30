import unittest
from itertools import product

from research.forward_loom.forge.forward_loom_forge import PERIOD, Report, commands, offset, packed, replay


class TestForge(unittest.TestCase):
    def test_sweep(self):
        for n in range(5):
            for raw in product("01", repeat=n):
                word = "".join(raw)
                result = replay(word)
                events = list(commands(word, 4*n+1))
                self.assertEqual(bool(result), "11" in events)

    def test_inputs(self):
        for bits in ("00110011", "1100100"):
            n = len(bits)
            lo = -PERIOD*(2*n+2)
            hi = PERIOD
            x = packed(bits, lo, hi)
            for j, b in enumerate(bits):
                other = bits[:j]+str(1-int(b))+bits[j+1:]
                q = -PERIOD*(n+j)+offset(n, j)-3
                self.assertEqual(x ^ packed(other, lo, hi), 1 << (q-lo))

    def test_generations(self):
        self.assertEqual(replay("01010"), [Report(1699, 1, 6), Report(2243, 3, 8)])
        self.assertEqual(replay("010100"), [])
        self.assertEqual(list(commands("010100", 100)).count("01"), 49)
        # Source order can differ on a mixture of the two kinds of report.
        self.assertEqual([r.source_step for r in replay("011")], [4, 2])

    def test_alterations(self):
        for word in ("01010", "101", "1111", "10101001", "0101010", "11", "1"):
            result = replay(word)
            for r in result:
                self.assertEqual(replay(word, drop=r.record), [s for s in result if s != r])
            if result[0].record % 2:
                self.assertEqual(replay(word, drop=result[0].record, direct=True), [])

    def test_invalid(self):
        for bits, drop in (("10x", None), ("01", 1), ("", 0)):
            with self.assertRaises(ValueError):
                replay(bits, drop)
        with self.assertRaises(ValueError):
            replay("1", drop=0, direct=True)


if __name__ == "__main__":
    unittest.main()
