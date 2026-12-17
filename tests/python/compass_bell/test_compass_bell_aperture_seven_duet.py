from itertools import product
import unittest

from research.compass_bell.seven_duet.compass_bell_aperture_seven_duet import compile_table, encode, evaluate, natural, replay


class OperativePair(unittest.TestCase):
    def test_unprepared(self):
        for n in (0, 4, 31):
            for a, b in product(range(2), repeat=2):
                pair, t = natural(n, a, b)
                self.assertEqual(pair, (a == b, a))
                self.assertEqual(t, (784, 770, 763, 882)[a+2*b]+70*n)

    def test_literal_inputs(self):
        n, gate = 3, 6
        x = encode(n, gate, 0, 0)
        for a, b in product(range(2), repeat=2):
            y = encode(n, gate, a, b)
            changed = {i+x.start for i, (u, v) in enumerate(zip(x.data, y.data)) if u != v}
            self.assertEqual(changed, {i for i, v in ((152, a), (165, b)) if v})
            pair, t = replay(n, gate, a, b)
            self.assertEqual(pair, (a == b, a))
            self.assertEqual(t, 985 if evaluate(gate, *pair) else None)

    def test_all_tables(self):
        codes = set()
        for table in range(16):
            gate = compile_table(table)
            codes.add(gate)
            for a, b in product(range(2), repeat=2):
                pair, t = replay(0, gate, a, b)
                self.assertEqual(evaluate(gate, *pair), evaluate(table, a, b))
                self.assertEqual(t, 775 if evaluate(table, a, b) else None)
        self.assertEqual(codes, set(range(16)))


if __name__ == "__main__":
    unittest.main()
