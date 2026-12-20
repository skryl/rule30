"""Independent payload records, literal request pins, and transmitted phase states."""

import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_fork as fork
from research.general.grid_revisit import grid_revisit_phase_fork_proof as proof
from research.general.orbits.orbits import EXE, sample


class Records(unittest.TestCase):
    def test_tables(self):
        folder = REPO_ROOT / "Rule30"
        self.assertEqual(proof.table(), (folder / "GridRevisitPhaseForkTable.lean").read_text())
        self.assertEqual(proof.check(), (folder / "GridRevisitPhaseForkCheck.lean").read_text())

    def test_requests(self):
        x = fork.install("000", "101")
        y = fork.install("101", "101")
        diff = [i for i, (a, b) in enumerate(zip(x.data, y.data, strict=True)) if a != b]
        self.assertEqual(diff, [fork.query(0), fork.query(2)])
        for k in range(3):
            self.assertEqual(y[fork.query(k)], int("010"[k]))
            self.assertEqual(y[fork.data(k)], int("010"[k]))
        self.assertEqual(y.right, fork.install("", "").right)
        self.assertEqual(len(y.right), 12226)

    def test_payload(self):
        a = fork.install("101", "000")
        b = fork.install("101", "010")
        diff = [i for i, (u, v) in enumerate(zip(a.data, b.data, strict=True)) if u != v]
        self.assertEqual(min(diff), fork.data(1))
        self.assertLess(max(diff), fork.HEAD + fork.WIDTH*2)
        self.assertGreater(len(diff), 1)  # coded record, distinct from the literal query
        with self.assertRaises(ValueError):
            fork.install("1", "")


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Travel(unittest.TestCase):
    def test_armed(self):
        for w in ("00", "01", "10", "11"):
            j = fork.HEAD + fork.WIDTH
            _, (word,) = sample(fork.install("11", w), [(238, j+238, 38)])
            self.assertEqual(int(word[::-1], 2), fork.CODE["base"][1])

    def test_active(self):
        for d in "01":
            for q, w in (("1", d), ("011", "0"+d+"1"), ("0011", "11"+d+"0")):
                v = fork.replay(q, w)
                self.assertEqual(v.tick, 11826+9180*q.index("1")+12*(d == "0"))
                self.assertEqual(v.state, "low" if d == "1" else "high")

    def test_silent(self):
        v = fork.replay("000", "101")
        self.assertIsNone(v.tick)
        self.assertIsNone(v.state)


if __name__ == "__main__":
    unittest.main()
