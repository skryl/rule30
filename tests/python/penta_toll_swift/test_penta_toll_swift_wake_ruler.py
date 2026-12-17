import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.penta_toll_swift.wake_ruler.penta_toll_swift_wake_ruler import (
    Reports, advance, date, depth, direct, glide, lanes, packed, path, repeated,
    seed, smooth, window,
)


TRIPLES = tuple(f"{i:03b}" for i in range(8))


def expected(g):
    a, b, c = map(int, g)
    return c ^ (a & b)


def cone_reports(gates, end):
    windows = [(t, f(t), 9) for t in range(end+1) for f in (path, glide)]
    _, raw = sample(seed(gates), windows, backend="python")
    return Reports(
        [t for t in range(end+1) if repeated(raw[2*t])],
        [t for t in range(1, end+1) if smooth(raw[2*t+1], raw[2*t-1])],
    )


class RulerTests(unittest.TestCase):
    def test_all_inputs(self):
        for m in (0, 1, 19):
            for i, row in enumerate(lanes(TRIPLES, m)):
                a, b, c = map(int, row.abc)
                self.assertEqual((row.sum_bit, row.output), (a ^ b, c ^ (a & b)))
                self.assertEqual(row.first, date(i, m))
                self.assertEqual(row.next_visit-row.first, 2 << depth(i))
                self.assertEqual(row.repeated_taps, f"{row.output}001")
                self.assertEqual(row.smooth_taps, row.repeated_taps)

    def test_packets_and_boundaries(self):
        for gates in product(TRIPLES, repeat=2):
            r1 = advance(packed(gates))
            r2 = advance(r1)
            for k in range(38):
                answer = k in (11, 23) and bool(expected(gates[k//12]))
                self.assertEqual(repeated(window(r2, k)), answer)
                self.assertEqual(smooth(window(r2, k), window(r1, k-1)), answer)

    def test_no_external_timing_gate(self):
        for t in range(16384):
            self.assertIn(glide(t+1)-glide(t), (0, 1))
            if t > 2:
                self.assertGreaterEqual(path(t), glide(t))
        # On a unit-speed step, the next +6 is forced high by the two
        # previous taps. The other bits are arbitrary.
        for bits in range(512):
            previous = f"{bits:09b}"
            current = f"{advance(bits) & 511:09b}"
            self.assertFalse(smooth(current, previous))

    def test_full_light_cones(self):
        for g in ("110", "010", "001"):
            gates = (g, "100")
            answer = Reports([2050, 6146], [2050]) if expected(g) else Reports([], [])
            self.assertEqual(direct(gates, 6150), answer)
            self.assertEqual(cone_reports(gates, 6150), answer)
        self.assertEqual(direct([], 6150), Reports([], []))

    def test_sole_sum(self):
        for p, q in product(TRIPLES, repeat=2):
            if p[1] == "1":
                other = ("1" if p[0] == "0" else "0")+p[1:]
                for i, pair, changed in [(0, (p, q), (other, q)), (1, (q, p), (q, other))]:
                    a, b = packed(pair), packed(changed)
                    difference = 1 << (depth(i)-2)
                    self.assertEqual(a ^ b, difference)
                    self.assertEqual(advance(a) ^ advance(b), difference)
        for p in ("010", "011", "110", "111"):
            other = ("1" if p[0] == "0" else "0")+p[1:]
            self.assertEqual(direct([p], 6150, (1, 9)), direct([other], 6150))

    def test_single_reversal_before_later_return(self):
        for g in TRIPLES:
            before = date(0, 1)-1
            runs = direct([g], 10243, (before, depth(0)-2))
            a, b, _ = map(int, g)
            expected_dates = [date(0, m) for m in range(3)
                              if expected(g) ^ ((a | b) if m else 0)]
            self.assertEqual(runs.repeated, expected_dates)
            self.assertEqual(runs.smooth, [2050] if expected(g) else [])

    def test_ordered_returns(self):
        for n in (1, 2, 8, 84):
            for m in (0, 1, 127):
                base = m << (12*n)
                dates = [base+date(i) for i in range(n)]
                self.assertTrue(all(a < b for a, b in zip(dates, dates[1:])))
                self.assertLess(dates[-1], (m+1) << (12*n))
                for i, t in enumerate(dates):
                    self.assertEqual(path(t), t-depth(i))

    def test_changing_time(self):
        for j in (1, 2, 16):
            for i in range(j):
                delayed = ["010"]*j+["110"]
                advanced = delayed.copy()
                advanced[i] = "110"
                first = lambda w: next(g.first for g in lanes(w) if g.output)
                self.assertEqual(first(delayed), date(j))
                self.assertEqual(first(advanced), date(i))
                self.assertEqual(advance(packed(delayed)) ^ advance(packed(advanced)),
                                 1 << (depth(i)-2))

    def test_wide_input(self):
        gates = TRIPLES*16
        last = list(lanes(gates, 9))[-1]
        self.assertGreater(last.first, 1 << 1500)
        self.assertEqual(last.output, 0)
        self.assertEqual(path(last.first), last.first-depth(len(gates)-1))

    def test_invalid(self):
        for bad in ("12", "0000", "0101", "01x"):
            with self.assertRaises(ValueError):
                seed([bad])
        for f in (path, glide, depth):
            with self.assertRaises(ValueError):
                f(-1)
        with self.assertRaises(ValueError):
            direct([], -1)


if __name__ == "__main__":
    unittest.main()
