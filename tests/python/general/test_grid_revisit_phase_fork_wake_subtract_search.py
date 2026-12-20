"""Test the set-valued reset search and concrete samples from its 26 outputs."""

from itertools import product
import re
import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_search as search
from research.general.lamp_stop.borrow import fit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Reset(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = {key: w.zfill(20) for key, w in search.discover().items()}

    def test_proof_table(self):
        root = REPO_ROOT / "Rule30"
        mask = (root / "GridRevisitPhaseForkWakeSubtractMask.lean").read_text()
        self.assertIn(hex(search.table()), mask)
        select = (root / "GridRevisitPhaseForkWakeSubtractSelect.lean").read_text()
        words = {(a, b): w.replace(",", "") for a, b, w in
                 re.findall(r"\| \.(\w+),\.(\w+) => \[([0-3,]+)\].map digit", select)}
        words["allThree", "allThree"] = re.search(
            r"def allThree := \[([0-3,]+)\].map digit", select).group(1).replace(",", "")
        self.assertEqual(self.words, words)
        choices = set(search.KEYS)-{"allThree"}
        self.assertEqual(set(words), set(product(choices, repeat=2)) | {("allThree", "allThree")})

    def test_arbitrary_tails(self):
        for controls, word in self.words.items():
            western = fit(f"{int(u):02b}" for u in word)
            for c, output in enumerate(controls):
                self.assertEqual(search.execute(c, word), output)
                for tail in ("0", "1", "10", "1100110101010000"):
                    x = Row(western+"0"+str(c), -len(western), right=tail)
                    windows = [(20+i, i-20, 2) for i in range(9)]
                    _, pairs = sample(x, windows, "python")
                    actual = "".join(str(min(2, int(v, 2))) for v in pairs)
                    self.assertEqual(actual, search.KEYS[output])


if __name__ == "__main__":
    unittest.main()
