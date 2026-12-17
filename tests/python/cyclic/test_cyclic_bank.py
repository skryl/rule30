from itertools import product
import unittest

from research.cyclic.bank.cyclic_bank import (
    BASE, BLANK, HIGH, LO, WIDTH, Record, capture, clock, compile_even, first,
    marked, next_tape, pin, second, seed, source, verify,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class BankTest(unittest.TestCase):
    def test_independent_inputs_and_fixed_exteriors(self):
        self.assertEqual(HIGH.bit_count(), 38)
        self.assertFalse((HIGH >> 241) & 1)
        self.assertEqual(int(BLANK[::-1], 2), BASE)
        for y in range(2):
            left, right = (Record(x, y).tile() for x in range(2))
            self.assertEqual([j for j in range(WIDTH) if left[j] != right[j]], [241])
        row = seed(compile_even("1011"))
        self.assertEqual(row.start, -4*WIDTH)
        for j in range(2*WIDTH):
            self.assertEqual(row[j], int(BLANK[j % WIDTH]))
            self.assertEqual(row[row.start-j-1], int(BLANK[-1-j % WIDTH]))
        for k in range(4):
            a = seed(compile_even("0000"))
            b = seed(compile_even("0"*k+"1"+"0"*(3-k)))
            diff = [j for j in range(a.start, 0) if a[j] != b[j]]
            self.assertEqual(diff, [pin(k+1)])

    def test_reference_light_cone_all_adjacent_variants(self):
        variants = [Record(p, h) for p, h in product(range(2), repeat=2)]
        for u, v in product(variants, repeat=2):
            x = seed((u, v))
            # Independent cell-by-cell check of the return across the seam.
            values = list(x.cone(-WIDTH-24, -WIDTH+17, 17))
            self.assertEqual(values[-1][17:], values[0][:-17])
            for i, record in enumerate((u, v), 1):
                q = record.present & record.high
                slot = list(x.cone(pin(i)+3, pin(i)+5, 9))[-1]
                self.assertEqual(slot, (q, q, record.present))

    def test_all_even_inputs_through_four(self):
        for word in words(4):
            if len(word) % 2:
                with self.assertRaises(ValueError):
                    compile_even(word)
            else:
                trace = verify(compile_even(word), original=word, backend="python", extra=0)
                self.assertEqual(trace.stream(second) == "", "1" not in word[::2])
        mixed = verify(compile_even("01101100"), original="01101100", backend="python")
        self.assertEqual(mixed.generated(), "00111100")
        self.assertEqual(mixed.stream(second), "11001100")
        # The direct all-input layout cannot use the marked family's detector.
        self.assertNotEqual(mixed.alarms(), [])

    def test_marked_alarm_and_single_site_changed_future(self):
        for prefix in ("", "101", "001011", "1111"):
            n = len(prefix)+1
            controls = [verify(marked(prefix, b), backend="python") for b in (0, 1)]
            for b, trace in enumerate(controls):
                expected = "00"*prefix.count("1")+"11"*b
                self.assertEqual(source(marked(prefix, b)), "".join("0"+d for d in prefix)+f"{b}0")
                self.assertEqual(trace.generated(), expected)
                self.assertEqual(trace.stream(second), "1100"*b)
                self.assertEqual(trace.alarms(), [] if b else [WIDTH*n+55])
                self.assertEqual(trace.temporal(), [] if b else [WIDTH*n+53])
                turned = capture(marked(prefix, b), flips=[(1, pin(n)+1)], backend="python")
                self.assertEqual(turned.frames[2:], controls[1-b].frames[2:])
                self.assertEqual(turned.layers[17], controls[1-b].layers[17])

    def test_four_way_pair_rewrite(self):
        for y in (0, 1):
            records = (Record(1, 1-y), Record(0, y), Record(1, y), Record(1, 1))
            i, n = 3, 3*WIDTH
            base = capture(records, backend="python")
            for a, b in product(range(2), repeat=2):
                flips = [(9, 244-n+k) for k, bit in enumerate((a, b)) if bit != y]
                run = capture(records, flips=flips, backend="python")
                x, z = run.frames[n+9], run.frames[n+43]
                self.assertTrue(clock(x))
                self.assertTrue(clock(z, 34))
                self.assertEqual(first(x), f"{a}{b}")
                self.assertEqual(second(z), next_tape(f"{a}{b}"))
                self.assertEqual(z[278-LO:281-LO], f"{a}{b}1")
                self.assertEqual(z[299-LO:303-LO], "1100")
                self.assertEqual(x[246-LO:], base.frames[n+9][246-LO:])
                self.assertEqual(z[280-LO:], base.frames[n+43][280-LO:])
                self.assertEqual(run.frames[n+10][245-LO], str(1-a))

    def test_direct_alarm_and_payload_interventions(self):
        records = marked("110", 0)
        n = WIDTH*len(records)
        edited = capture(records, flips=[(9, 245-n)], backend="python")
        self.assertNotIn(n+55, edited.alarms())
        x = seed(records)
        # A raw NAND edit in each independent experiment inverts the later
        # data bit and preserves the flag, even in an absent record.
        for i, r in enumerate(records, 1):
            _, result = sample(x, [(WIDTH*i+2, 241, 2)], backend="python", flip=(2, pin(i)))
            self.assertEqual(result, [f"{r.high & r.present}{r.present}"])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            compile_even("0x")
        with self.assertRaises(ValueError):
            marked("0", 2)
        with self.assertRaises(ValueError):
            capture((), extra=-1)


if __name__ == "__main__":
    unittest.main()
