"""Compare the native search and Z3 synthesis with exhaustive enumeration."""

from itertools import product
import unittest

from research.general.experiments.experiments import BASE, native
from research.general.rule30.rule30 import Program, Row
from research.general.search.search import Code, counterexample, synthesize


def exhaustive(rules, bound, steps, width, period, stride, detector):
    """Independent enumeration over all input code bits, including unused tails."""
    program = Program(tuple(rules.split(",")))
    blocks = ["".join(t) for t in product("01", repeat=width)]
    tails = ["".join(t) for t in product("01", repeat=period)]
    for a, b, e in product(blocks, repeat=3):
        if len({a, b, e}) < 3:
            continue
        for lft, rgt in product(tails, repeat=2):
            empty = Row(e[::-1], 1-width, lft, rgt)
            pattern = "".join(str(empty[i]) for i in range(1-detector, 1))
            code = Code(a, b, e, lft, rgt, pattern)
            if counterexample(program, code, bound, steps, stride) is None:
                yield code


class SearchTest(unittest.TestCase):
    def test_small_boxes(self):
        for vals in [
            ("11,", 0, 1, 2, 1, 1, 3),
            ("", 1, 2, 2, 2, 2, 3),
            ("0,11", 2, 1, 3, 1, 3, 2),
            ("1", 2, 0, 2, 1, 2, 2),
            (",1", 2, 2, 2, 1, 2, 1),
        ]:
            params = dict(zip(BASE, vals, strict=True))
            with self.subTest(params=params):
                witnesses = set(exhaustive(**params))
                result = native(**params)
                self.assertEqual(len(witnesses), result["matches"])
                self.assertEqual(result["tested"], 1 << (3*params["width"]+2*params["period"]))
                smt = synthesize(Program(tuple(vals[0].split(","))), *vals[1:4],
                                 vals[5], vals[4], detector=vals[6])
                self.assertEqual(smt["status"], "sat" if witnesses else "unsat")
                if witnesses:
                    self.assertIn(Code(**result["code"]), witnesses)
                    self.assertIn(Code(**smt["code"]), witnesses)

    def test_simd_matches_scalar(self):
        params = dict(BASE, width=5, period=4, stride=7, steps=1)
        scalar = native(backend="scalar", **params)
        self.assertGreater(scalar["matches"], 0)
        for backend in ("auto", "avx2", "avx512"):
            try:
                result = native(backend=backend, **params)
            except RuntimeError as exc:
                if "unsupported backend" in str(exc):
                    continue
                raise
            for key in ("matches", "code", "tested"):
                self.assertEqual(result[key], scalar[key])

    def test_extended_counterexample(self):
        result = native(**BASE)
        self.assertEqual(result["matches"], 2)
        code = Code(**result["code"])
        program = Program(("11", ""))
        self.assertIsNone(counterexample(program, code, 2, 2, 10))
        self.assertIsNotNone(counterexample(program, code, 2, 3, 10))
        self.assertEqual(native(**dict(BASE, steps=3))["matches"], 0)

    def test_native_invalid(self):
        for arg in [dict(width=1), dict(period=0), dict(width=22), dict(rules="12")]:
            with self.assertRaises(RuntimeError):
                native(**arg)
