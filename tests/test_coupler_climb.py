import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.coupler.climb.coupler_climb import emit, replay


class TestClimb(unittest.TestCase):
    def test_tables(self):
        source = Path(__file__).resolve().parents[1] / "Rule30" / "CouplerClimbTable.lean"
        for send in (False, True):
            out = io.StringIO()
            with redirect_stdout(out):
                emit(send)
            self.assertIn(out.getvalue().strip(), source.read_text())

    def test_fixed_input(self):
        for n in (0, 1, 3, 7):
            for c in (0, 1):
                for tail in (0, 0x15AB):
                    for v in (0, 1):
                        east = (v + 2*tail) << (32*n)
                        result = replay(n, c, east)
                        self.assertEqual(result[1:], (v, 403*n+310 if c == v else None))
                        if n == 0:
                            self.assertEqual(replay(n, c, east, "python")[1:], result[1:])

    def test_moving_source(self):
        for n, east in ((1, 0x5DFFE913), (2, 0x2FDDC0168947), (4, 0x739FE22A44)):
            z = east
            for _ in range(16*n):
                z ^= (z >> 1) | (z >> 2)
            for c in (0, 1):
                self.assertEqual(replay(n, c, east)[1:],
                                 (z & 1, 403*n+310 if c == (z & 1) else None))
