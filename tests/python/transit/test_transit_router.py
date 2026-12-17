import unittest
from itertools import product

from research.transit.instruction.transit_instruction import ROOT
from research.transit.router.transit_router import (ROOT_BASE, advance, bit, chain, code, diagnostic, encode,
                            parse, recover, sample, stack, synthesize, verify)


class RouterTest(unittest.TestCase):
    def test_root(self):
        g = synthesize(ROOT_BASE)
        self.assertEqual((g.j, g.q, g.p, g.phase, g.contact, g.delay), (4, 5, 4, 4, 2, 4))
        self.assertEqual((g.child(0).word, g.child(1).word), (0x37, 0x27))
        self.assertEqual(len(g.table()), 4*g.p)

    def test_program(self):
        for word, b, d in product(("", "0", "1", "01"), range(2), range(2)):
            g = stack(word, b)[-1]
            x = encode(word, b, d, 3, 96)
            self.assertEqual(recover(x, 96, 3), (word, b, d, 3))
            for n in (1, g.p-1, g.p, g.p+1, 2*g.p-1):
                y = advance(x, n, 96)
                self.assertEqual(parse(y, 96)[:2], (word, b))
            with self.assertRaises(ValueError):
                parse(x, g.q)

    def test_same_upper_cells(self):
        for word in ("", "0", "10"):
            g = stack(word, 0)[-1]
            mask = (1 << g.j)-1
            upper = {encode(word, b, d, h, 96) & mask
                     for b, d, h in product(range(2), range(2), range(4))}
            self.assertEqual(len(upper), 1)

    def test_feedback(self):
        gates = stack("01", 1)
        self.assertEqual({g.delta for g in gates}, {0, 1})
        for g in gates:
            diagnostic(g, "python")
        report = verify("01", 1, 0, 5, 6, "python")
        self.assertEqual(report.stops, (-24, -23, -28))
        self.assertEqual((report.chains, report.latency), (4, 963))
        self.assertEqual(report.connections, (192, 48, 24, 12, 6))
        rows = sample(encode("01", 1, 0, 5, 96), 96, 2049, "python")
        dates = chain(rows, 1085, gates, list(map(int, code("01", 1))))
        self.assertEqual(dates, (1085, 1100, 1163, 1289, 1541, 2048))
        self.assertEqual([bit(rows[t], g.j) for t, g in zip(dates, gates)], [0, 1, 0, 0, 1, 0])

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        for b, d in product(range(2), repeat=2):
            self.assertEqual(verify("01", b, d, 5, 6),
                             verify("01", b, d, 5, 6, "python"))
        for g in stack("01", 1):
            diagnostic(g)

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_complete_patch(self):
        word, h = "1", 2
        for b, d in product(range(2), repeat=2):
            g = stack(word, b)[-1]
            width = g.q+1+2*g.p*(2*h+3)
            x = encode(word, b, d, h, width)
            y = encode(word, b, 1-d, h+(d ^ b), width)
            self.assertEqual(sample(x, width, g.p, "auto")[-1], y)


if __name__ == "__main__":
    unittest.main()
