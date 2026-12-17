import io
import unittest
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path

from research.coupler.adjacent.coupler_adjacent import BASE, emit, key, replay


class TestAdjacent(unittest.TestCase):
    def test_paths(self):
        out = io.StringIO()
        with redirect_stdout(out):
            emit()
        source = Path(__file__).resolve().parents[1] / "Rule30" / "CouplerAdjacentTable.lean"
        self.assertIn(out.getvalue().strip(), source.read_text())

    def test_header(self):
        for a, b in product(range(2), repeat=2):
            z = key(a, b)
            self.assertEqual(z >> 33, a)
            self.assertEqual(z >> 32 & 1, 1-b)
            self.assertEqual(z % (1 << 32), BASE)
        for z in ((2, 1), (0, -1)):
            with self.assertRaises(ValueError):
                key(*z)

    def test_replay(self):
        for a, b, backend in product(range(2), range(2), ("auto", "python")):
            for tail in ("", "1", "00101001"*20, "10"*100, "1"*230):
                want = (None, None) if a and b else (87, 88)
                self.assertEqual(replay(a, b, tail, backend)[1:], want)
