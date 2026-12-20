from itertools import permutations, product
from pathlib import Path
import re
import unittest

from research import REPO_ROOT
from research.bobbin.relay import bobbin_relay_rail as rail


class TestRail(unittest.TestCase):
    def test_raw_register(self):
        rail.check_tables()
        for offsets in (rail.SHORT, rail.MONITOR):
            ids = [rail.extract(rail.code(a, 0), offsets) for a in rail.STATES]
            self.assertEqual(len(set(ids)), 5)
            for a in rail.STATES:
                self.assertEqual(ids[a], rail.extract(rail.code(a, 1), offsets))

    def test_s5(self):
        p = Path(REPO_ROOT, "Rule30/BobbinRelayRailPermute.lean")
        body = p.read_text().split("def table : List Nat := [", 1)[1].split("]", 1)[0]
        ws = rail.certificate()
        self.assertEqual(ws, [int(n) for n in re.findall(r"\d+", body)])
        self.assertEqual(len(ws), 120)
        for perm, n in zip(permutations(rail.STATES), ws):
            w = rail.unpack(n)
            self.assertLessEqual(len(w), 8)
            for i, j in enumerate(perm):
                self.assertEqual(rail.trace(i, w)[-1], j)

    def test_uniform_pair(self):
        for b, a in product(range(2), rail.STATES):
            w = f"0{b}1{1-b}0011"
            self.assertEqual(rail.trace(a, w)[-1], (a+b) % 5)

    def test_contacts(self):
        w = "010110110"
        for a in rail.STATES:
            ordinary = rail.trace(a, w)
            for j in range(len(w)):
                affected = rail.trace(a, w, flip=j)
                self.assertEqual(ordinary[:j+1], affected[:j+1])
                self.assertTrue(all(i != k for i, k in zip(ordinary[j+1:], affected[j+1:])))
                revised = w[:j] + str(1-int(w[j])) + w[j+1:]
                self.assertEqual(rail.trace(a, w, control=j), rail.trace(a, revised))

    @unittest.skipUnless(rail.EXE.is_file(), "make orbit_fast to run the forward replay")
    def test_ordinary_forward(self):
        for mode, expected in (("none", 2), ("state", 3), ("instruction", 1)):
            self.assertEqual(rail.direct(flip=mode)[1], (0, expected))


if __name__ == "__main__":
    unittest.main()
