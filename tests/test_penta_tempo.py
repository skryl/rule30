import unittest

from research.penta.tempo.penta_tempo import MOVE, SIGNAL, SLOT, checked, compile_two, date, sizes


def trace(i, digits):
    cost = 0
    out = []
    for p in map(int, i):
        next_digits = ""
        for d in map(int, digits):
            cost += (5, 2, 5, 1)[d]
            if d != 3:
                next_digits += str(p)
            p = (p + 2 * (d == 1) + (d == 3)) % 5
        digits = next_digits
        out.append(str(p))
    return "".join(out), digits, cost


class TempoTest(unittest.TestCase):
    def test_price_tables(self):
        for b in range(2):
            for q, i in enumerate(SIGNAL):
                for d, slot in enumerate(SLOT[b]):
                    self.assertEqual(len(slot), 191)
                    self.assertEqual(trace(i, slot), (i, str(d) if b == q else "", 1690))
        for k, i, j in ((0, "00000", "00000"), (0, "02030", "02030"),
                        (1, "00000", "02030"), (2, "02030", "00000"),
                        (3, "02030", "20300")):
            self.assertEqual(len(MOVE[k]), 521)
            self.assertEqual(trace(i, MOVE[k]), (j, "", 2970))

    def test_data_independent_clock(self):
        # With one label and two distinct tables the report dates still agree.
        n = 114
        for op, expected in ((("halt",), 1), (("decX", 0, 0), 0)):
            p = (op,)
            g = compile_two(p)
            self.assertEqual(5 * g.length[g.program], 5 * sizes(n).volume)
            self.assertEqual([g.binary(g.program, i) for i in range(5)], [0, 0, 0, 1, 0])
            result = list(checked(g, p, 0, 1, 0, 6, 3))
            self.assertEqual(result, [(date(n, 6, k), expected) for k in range(3)])

    def test_universal_shift(self):
        n = 57 * 720
        s = sizes(n)
        for i in (1, 8, 93):
            h = 4**i
            for k in (0, 1, 5):
                self.assertEqual(date(n, h, k) + (s.pair_cost - 10 * s.width) * (h - 1),
                                 date(n, 1, i + k))


if __name__ == "__main__":
    unittest.main()
