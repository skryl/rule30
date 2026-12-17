"""Compare the bit-sliced first-step sieve with ordinary physical rows."""
from itertools import product
import json
from pathlib import Path
import unittest

from research.general.feedback.feedback import Layout, check, search, sieve, states, update

ROOT = Path(__file__).resolve().parents[1]


class FeedbackTests(unittest.TestCase):
    def test_recurrence(self):
        self.assertEqual(len(list(states(4))), 32)
        self.assertEqual([update(s) for s in ["111", "110", "101", "010"]],
                         ["110", "100", "011", "101"])

    def test_exhaustive_tiny(self):
        left, right = ["0", "10"], ["0", "001"]
        for n, width, last in [(1, 2, 12), (1, 3, 6), (2, 2, 5)]:
            words = ["".join(w) for w in product("01", repeat=width)]
            expected = set()
            for a, b, l, r, rev, j, t in product(words, words, left, right, (False, True),
                                                 range(width), range(1, last+1)):
                if a[j] == b[j]:
                    continue
                spec = Layout(a, b, l, r, rev, j, t)
                exact, failed = check(spec, n, 1)
                if failed is None:
                    expected.add((spec, exact))
            for backend in ["scalar", "auto"]:
                _, hits = sieve(n, width, 1, last, left, right, backend)
                self.assertEqual(set(hits), expected)
                self.assertEqual(len(hits), len(expected))
            if n == 1:
                self.assertTrue(expected)

    def test_archived_sweep(self):
        archive = [json.loads(line) for line in (ROOT/"results/feedback.jsonl").read_text().splitlines()]
        self.assertEqual([(a["queue"], a["width"]) for a in archive],
                         list(product(range(2, 5), range(3, 7))))
        self.assertEqual(sum(a["layouts"] for a in archive), 303525600)
        self.assertEqual(sum(a["probes"] for a in archive), 889432320)
        hits = [h for a in archive for h in a["hits"]]
        self.assertEqual(len(hits), 16)
        for hit in hits:
            self.assertFalse(hit["exact_first"])
            self.assertEqual(hit["first_failure"]["tick"], 2*hit["layout"]["stride"])
        for a in archive:
            for backend in ["scalar", "auto"]:
                result = search(a["queue"], a["width"], backend=backend)
                self.assertEqual(result, dict(a, backend=result["backend"]))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Layout("00", "10", "1", "0", False, 1, 4)
        with self.assertRaises(ValueError):
            search(2, 2, rotations=0)
