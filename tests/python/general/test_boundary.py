"""Test the boundary search against explicit cones and the archived runs."""
import json
import unittest

from research.general.boundary_search.boundary_search import ARCHIVE, search
from research.general.pass_search.pass_search import Layout, conflict, native, trials


class BoundaryTests(unittest.TestCase):
    def test_raw_exteriors(self):
        # Up to the first checkpoint this gives each exterior cell exactly
        # one independent bit. The nearest left site belongs to the header.
        for tau in (4, 5, 6):
            t = 2 + tau
            ref = native(2, t-1, 1, t+2, trials(2, tau, 1, 1))
            with self.subTest(tau=tau):
                row = search(2, tau, "lookup")
                self.assertEqual(row["one_bit_matches"], ref["prefixes"][-1]["matches"])
                self.assertEqual(row["matches"], 0)
                exact = search(2, tau, "exact")
                for key in ("one_bit_matches", "one_bit_classes", "extensions", "matches"):
                    self.assertEqual(row[key], exact[key])

    def test_records(self):
        rows = list(map(json.loads, ARCHIVE.read_text().splitlines()))
        self.assertEqual({(r["width"], r["tau"], r["mode"]) for r in rows},
                         {(b, t, m) for b in (2, 3, 4) for t in range(2*b, 2*b+3)
                          for m in ("exact", "lookup") if b != 2 or m == "lookup"})
        self.assertEqual(len(rows), 15)
        for row in rows:
            b, tau, mode = row["width"], row["tau"], row["mode"]
            with self.subTest(width=b, tau=tau, mode=mode):
                self.assertEqual(row["nominal"], 2**(5*b + 2*(2*tau+b)))
                self.assertEqual(row["right_bits"], [tau+2*b, 2*tau+3*b])
                if b == 4 and mode == "lookup":
                    self.assertEqual(row["status"], "sat")
                    self.assertNotIn("matches", row)
                    layout = Layout(**row["layout"])
                    self.assertIsNone(conflict(layout, trials(b, tau, 2, 1)))
                    for n, p in ((3, 1), (2, 2)):
                        fail = conflict(layout, trials(b, tau, n, p))
                        self.assertIsNotNone(fail)
                        self.assertEqual(fail, row[f"failure_{n}_{p}"])
                    self.assertEqual(search(b, tau, mode, first=True), row)
                else:
                    self.assertEqual(row["status"], "unsat")
                    self.assertEqual(row["matches"], 0)
                    self.assertGreater(row["one_bit_matches"], 0)
                    if b == 2 or mode == "exact" and tau <= 8:
                        self.assertEqual(search(b, tau, mode), row)
