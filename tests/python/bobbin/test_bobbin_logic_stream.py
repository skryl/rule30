from itertools import product
import unittest

from research.bobbin.logic_blocks.bobbin_logic_blocks import eight, load, weave
from research.bobbin.logic_stream.bobbin_logic_stream import ledger, phase_four, shift, weight


def binary(n):
    for bits in product("01", repeat=n):
        yield "".join(bits)


def encode(bits, zero, one):
    return "".join(one if b == "1" else zero for b in bits)


class StreamTests(unittest.TestCase):
    def test_first_eight_bits_differ_even_in_variable_length_codes(self):
        codes = [w for n in (1, 2, 3) for w in binary(n)]
        for zero, one in product(codes, repeat=2):
            if zero + one == one + zero:
                continue
            for letter, marker in product(("0", "1"), ("00100000", "00010000")):
                a, b = [encode(x, zero, one) for x in (weave(letter), marker)]
                self.assertEqual(len(a), len(b))
                self.assertNotEqual(a, b)

    def test_marker_breaks_surplus_period(self):
        for bit, payload in product(("0", "1"), ("01", "101")):
            q = phase_four(payload, bit + "0" * 16 + "1")
            q.run(8)
            mark = q.bits[8*17:8*18]
            run = weave("0" * 16)
            self.assertTrue(shift(run, run, 8))
            self.assertFalse(shift(run + mark, run + mark, 8))

    def test_excess_weight_forbids_small_shifts(self):
        for payload, initial, u in product(("0101", "10101"), "01", binary(3)):
            if weight(payload, u) <= 2 * len(u):
                continue
            tail = "0011011" * 18
            q = phase_four(payload, initial + u + tail)
            q.run(8)
            old = q.bits
            q.run(8 * len(u))
            self.assertEqual(q.bits, weave(tail) + "".join(
                eight(payload)[4 + int(b)] for b in initial + u))
            for zero, one in (("0", "1"), ("31", "03"), ("22", "1")):
                x, y = [encode(w, zero, one) for w in (old, q.bits)]
                self.assertFalse(any(shift(x, y, k) for k in range(len(tail) + 1)))

    def test_high_cost_between_all_literal_queue_cuts(self):
        for write in range(5):
            q = load(write, (4, 0, 3, 1, 2, 4), ())
            history = []
            while q.cells and q.clock < 80:
                _, left, right = q.snapshot()
                for x, paid in history:
                    self.assertTrue(shift(x, left + right, q.highs - paid))
                history.append((left + right, q.highs))
                q.step()

    def test_two_label_minimum_on_all_high_segments(self):
        for n in range(1, 10):
            best = min(ledger("0101", "1" * n, f)[-1]
                       for f in product(range(2), repeat=n + 1))
            self.assertEqual(best, sum(n - j + 1 for j in range(2, n + 1, 2)))

    def test_ledger_inequalities_and_unmarked_controls(self):
        for w, labels in product(binary(5), product(range(2), repeat=6)):
            paid = ledger("0110", w, labels)
            for i, j in product(range(6), repeat=2):
                if i < j and labels[i] == labels[j] and weight("0110", w[i:j]) > 2*(j-i):
                    self.assertGreater(paid[j] - paid[i], len(w) - j)
            self.assertEqual(ledger("01", w, labels)[-1], 0)
        with self.assertRaises(ValueError):
            phase_four("01", "10")
        with self.assertRaises(ValueError):
            ledger("01", "11", [0])


if __name__ == "__main__":
    unittest.main()
