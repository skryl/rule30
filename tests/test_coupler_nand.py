import io
import unittest
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path

from research.coupler.nand.coupler_nand import QUIET, RISE, FLAT, emit, key, replay
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row


class TestCouplerNand(unittest.TestCase):
    def test_corridors(self):
        out = io.StringIO()
        with redirect_stdout(out):
            emit()
        source = Path(__file__).resolve().parents[1] / "Rule30" / "CouplerNandTable.lean"
        self.assertIn(out.getvalue().strip(), source.read_text())

    def test_exact_wire_neighborhood(self):
        # Two ticks to site 31 use only sites through 33.
        for loc, a, b, end in product((28, 29), range(2), range(2), range(4)):
            word = key(a, b, loc)
            self.assertEqual(word >> 30, a)
            self.assertEqual(word >> (loc-1) & 1, 1-b)
            self.assertEqual(word ^ QUIET, (1-a) << 30 | (1-b) << (loc-1))
            row = Row(f"{word | end << 31:033b}"[::-1], 1, wall(2))
            _, (data,) = sample(row, [(2, 1, 31)], "python")
            field = int(data[::-1], 2)
            if a and b:
                self.assertEqual(field, FLAT)
            else:
                self.assertEqual(field % (1 << 29), RISE)

    def test_replay(self):
        for loc, a, b, backend in product((28, 29), range(2), range(2),
                                           ("auto", "python")):
            for tail in ("", "1010000110"*27, "1"*209, "0001"*64):
                wire = 1-a*b
                self.assertEqual(replay(a, b, loc, tail, backend)[1:],
                                 (wire, 74 if wire else None, 75 if wire else None))
                if not wire:
                    self.assertEqual(replay(a, b, loc, tail, backend, raise_wire=True)[1:],
                                     (0, 74, 75))

    def test_inputs(self):
        for z in ((2, 1, 29), (0, -1, 29), (1, 0, 30)):
            with self.assertRaises(ValueError):
                key(*z)
