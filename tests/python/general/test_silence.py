"""Check the complete header sweep and independently replay the close cases."""
from itertools import product
import json
import unittest

from research.general.pass_search.pass_search import PILOT
from research.general.silence.silence import HORIZON, ROOT, ZEROS, check, encode, patterns


class SilenceTests(unittest.TestCase):
    def test_quiet(self):
        for word in ZEROS+["1", "010"]:
            states = list(PILOT.states(word, 12))
            self.assertFalse(any(q == 2 and x.startswith("1") for q, x in states))
            self.assertTrue(not states[-1][1] or states[-1] in states[:-1])
        self.assertEqual(list(PILOT.states("001", 2))[-1], (2, "1"))

    def test_cone(self):
        for w in ("0", "1", "010"):
            row = encode(4, 3, 3, 216069, 3, w)
            self.assertEqual((row.left, row.right), ("011", "000"))
            direct = [sum(x << i for i, x in enumerate(values))
                      for values in row.cone(0, 4, HORIZON)]
            self.assertEqual(direct, list(patterns(row, HORIZON)))
            if w == "010":
                self.assertEqual(direct.index(21), 243)
            else:
                self.assertNotIn(21, direct)

    def test_archive(self):
        records = (ROOT / "results/silence.jsonl").read_text().splitlines()
        rows = list(map(json.loads, records))
        self.assertEqual([(r["width"], r["left"], r["right"]) for r in rows],
                         list(product(range(1, 7), [3, 4], [3, 4])))
        self.assertEqual(sum(r["tested"] for r in rows), 5767888896)
        self.assertEqual(sum(len(r["residuals"]) for r in rows), 66)
        for row in rows:
            b, l, r = row["width"], row["left"], row["right"]
            self.assertEqual(row["tested"], 2**(b+r+11)*(2**b-1)*(8 if l == 3 else 14))
            self.assertFalse(row["remaining"])
            for i, o, absent in row["residuals"]:
                self.assertEqual(absent, 1 << 21)
                self.assertNotEqual(i % (1 << b), o)
                self.assertNotIn(encode(b, l, r, i, o, "0").left, {"1010", "0101"})
                observed = set()
                for word in ZEROS + ["1"]:
                    observed.update(patterns(encode(b, l, r, i, o, word), HORIZON))
                self.assertEqual(set(range(32))-observed, {21})
                self.assertIn(21, patterns(encode(b, l, r, i, o, "010"), HORIZON))
            if (b, l, r) in ((1, 4, 3), (4, 3, 3)):
                for backend in ("scalar", "auto"):
                    actual = check(b, l, r, backend=backend)
                    self.assertEqual(actual, dict(row, backend=actual["backend"]))
