"""Compare the SIMD filter, SMT search and direct evolution on the pilot."""
from itertools import permutations, product
import json
from pathlib import Path
import unittest

from pass_search import PILOT, Layout, Trial, advance, check, conflict, native, synthesize, trials
from rule30 import Program, words


def blocks(n):
    return ["".join(bits) for bits in product("01", repeat=n)]


def brute(width, header, left, right, cases):
    """Count every prefix using the scalar cone and an explicit dictionary."""
    counts = [0]*len(cases)
    for z, o, e in permutations(blocks(width), 3):
        for h, l, r in product(blocks(header), blocks(left), blocks(right)):
            candidate = Layout(z, o, e, h, l, r)
            for j in range(len(cases)):
                if conflict(candidate, cases[:j+1]):
                    break
                counts[j] += 1
    return counts


class PassTests(unittest.TestCase):
    def test_sweep_records(self):
        path = Path(__file__).resolve().parents[1] / "results" / "passes.jsonl"
        rows = list(map(json.loads, path.read_text().splitlines()))
        self.assertEqual(len(rows), 30)
        self.assertEqual(sum(row["tested"] for row in rows), 30198067200)
        for row in rows:
            bits = 3*row["width"] + row["header"]
            self.assertEqual(row["tested"], sum(2**(bits+l+r)
                                                for l, r in product(row["left"], row["right"])))
            self.assertEqual(row["counts"], sorted(row["counts"], reverse=True))
            self.assertEqual(row["counts"][-1], 0)
        self.assertEqual(sum(row["counts"][9] for row in rows if len(row["counts"]) > 9), 93)

    def test_padded_oracle(self):
        for program, mark in [(PILOT, 2), (Program(("1010", "")), 1)]:
            for start in range(len(program.rules)):
                for n in range(6):
                    for row in product("01.", repeat=n):
                        slots = "".join(row)
                        bits = slots.replace(".", "")
                        *steps, (q, tape) = program.states(bits, len(bits), start)
                        hit = any(i == mark and x.startswith("1") for i, x in steps)
                        phase, out, seen = advance(start, slots, program, mark)
                        self.assertEqual((phase, out.replace(".", ""), seen), (q, tape, hit))
                        self.assertEqual(len(out), n*max(map(len, program.rules)))

    def test_growth_and_order(self):
        program = Program(("100010", "010100", ""))

        def encode(word):
            return "".join("100" if x == "0" else "010" for x in word)

        for word in words(4):
            current = word
            slots = encode(word) or "."
            for n in range(1, 5):
                phase, slots, hit = advance(0, slots, program, 2)
                current = "".join("01" if x == "0" else "10" for x in current)
                logical = slots.replace(".", "")
                self.assertEqual((phase, logical, hit), (0, encode(current), False))
                self.assertEqual(logical[1::3][::2**n], word)

    def test_mark_and_cumulative_clock(self):
        cases = trials(2, 4, 3, 3)
        self.assertIn(Trial("1", 2, 16, "01..$"), cases)
        self.assertIn(Trial("0", 3, 34, "........$"), cases)
        self.assertFalse(any(c.word == "001" for c in cases))
        self.assertEqual([c for c in cases if c.word == "11"], [Trial("11", 1, 10, "1001$")])

    def test_exhaustive_prefix_counts(self):
        for b, h, l, r in [(2, 2, 2, 1), (3, 1, 1, 1)]:
            cases = trials(b, 2*b, 1, 2)
            ref = brute(b, h, l, r, cases)
            with self.subTest(width=b):
                result = native(b, h, l, r, cases)
                self.assertEqual(result["tested"], 2**(3*b+h+l+r))
                self.assertEqual([x["matches"] for x in result["prefixes"]], ref)

    def test_backends_and_replay(self):
        # Prefix three observes the *second* pass of 0 at tick 24.
        params = dict(width=3, header=3, left=1, right=1, tau=6, bound=1, passes=2)
        ref = check(**params, backend="scalar")
        self.assertEqual(ref["counts"], [2212, 108, 1, 0])
        self.assertEqual(ref["conflict"]["ticks"], 24)
        for backend in ("auto", "avx2", "avx512"):
            try:
                other = check(**params, backend=backend)
            except RuntimeError as exc:
                if "unsupported backend" in str(exc):
                    continue
                raise
            self.assertEqual(other, dict(ref, backend=other["backend"]))

    def test_arbitrary_exteriors(self):
        for tau in (4, 6):
            cases = trials(2, tau, 2, 1)
            self.assertEqual(synthesize(2, cases)["status"], "unsat")
            self.assertEqual(synthesize(2, cases[:2])["status"], "sat")

    def test_smt_records(self):
        path = Path(__file__).resolve().parents[1] / "results" / "exteriors.jsonl"
        records = list(map(json.loads, path.read_text().splitlines()))
        self.assertEqual(len(records), 10)
        for row in records:
            self.assertIn(row["status"], {"sat", "unsat", "unknown"})
            if row["status"] != "sat":
                continue
            layout = Layout(**row["layout"])
            for b, p in [(2, 1), (3, 1), (2, 2)]:
                cases = trials(row["width"], row["tau"], b, p)
                observed = conflict(layout, cases, gap=row["gap"], exact=row["exact"])
                self.assertEqual(observed, row.get(f"failure_{b}_{p}"))

    def test_wider_background_witness(self):
        layout = Layout("0111", "0100", "0011", "00000111110010111010",
                        "0", "0011100110100100010001000001")
        self.assertIsNone(conflict(layout, trials(4, 8, 2, 1)))
        self.assertIsNotNone(conflict(layout, trials(4, 8, 2, 1), exact=True))
        self.assertEqual(conflict(layout, trials(4, 8, 3, 1))["word"], "000")
        failure = conflict(layout, trials(4, 8, 2, 2))
        self.assertEqual(failure, dict(word="0", number=2, ticks=32, site=24, block="0111",
                                       expected=".", previous="0"))

    def test_invalid(self):
        for args in [(1, 3, 1, 1), (22, 1, 1, 1), (2, 3, 0, 1)]:
            with self.assertRaises(RuntimeError):
                native(*args, trials(2, 4, 1, 1))
        with self.assertRaises(RuntimeError):
            native(2, 3, 1, 1, [Trial("0", 1, -1, "$")])
        with self.assertRaises(ValueError):
            advance(0, "1a")
        with self.assertRaises(ValueError):
            trials(2, 4, 1, 0)
