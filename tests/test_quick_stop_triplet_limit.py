import unittest
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import PRELUDE, TAIL
from research.quick_stop.triplet_limit.quick_stop_triplet_limit import (
    WIDTH, WITNESS, cover, layers, lean, prove, reason, witness,
)
from research.general.rule30.rule30 import Row


class TripletLimitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.steps = layers()
        cls.table = cover(cls.steps)

    def test_cover(self):
        self.assertEqual(list(map(len, self.steps[::11])), [1600, 295, 144, 87, 60, 15, 0])
        self.assertEqual(sum(map(len, self.table)), 3702)
        prove(self.table)
        with self.assertRaises(AssertionError):
            prove(self.table[:1] + [{}] + self.table[2:])

    def test_regenerate(self):
        path = Path(__file__).resolve().parents[1]/"Rule30"/"QuickStopTripletLimitTable.lean"
        with redirect_stdout(StringIO()) as out:
            lean(self.table)
        self.assertIn(out.getvalue(), path.read_text())

    def test_sharp(self):
        x = Row(PRELUDE[::-1]+f"{WITNESS:b}"[::-1], 1-len(PRELUDE), TAIL)
        for backend in ("python", "auto"):
            _, rows = sample(x, [(t, 1, WIDTH) for t in range(0, 67, 11)], backend)
            words = [int(r[::-1], 2) for r in rows]
            self.assertEqual(words, list(witness()))
            self.assertEqual([reason(z, WIDTH, 11*i) for i, z in enumerate(words)],
                             [0, 0, 0, 0, 0, 0, 12])

    def test_four(self):
        for a, b in product("01", repeat=2):
            q = a+"1"+b+"1"
            for j in range(7):
                self.assertEqual(len(q), 4-j%2)
                q = q[1:]+("01" if j%2 and q[0] == "1" else "")
