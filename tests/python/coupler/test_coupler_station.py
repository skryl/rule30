import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.coupler.station.coupler_station import PLATE, START, WALL, column, emit, replay, stages
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def natural(bitset, ending, backend):
    word = 0x63e6e22f16 + (ending << 41)
    for j, site in enumerate((24, 30, 41)):
        if (bitset >> j) & 1:
            word ^= 1 << (site-1)
    seed = Row(f"{word:b}"[::-1], 1, WALL, "0")
    _, rows = sample(seed, [(t, 0, 2) for t in range(330)], backend)
    return next((t for t, w in enumerate(rows) if w == "01"), None)


class TestStation(unittest.TestCase):
    def test_contact(self):
        self.assertEqual(START % (1 << 40),
                         sum(column(i+1, 11) << i for i in range(40)))
        for backend in ("auto", "python"):
            for bit in (0, 1):
                for flip in (False, True):
                    event = None if bit ^ flip else 286
                    self.assertEqual(replay(bit, backend, veto=flip)[1:], (PLATE, bit, event))

    def test_certificates(self):
        for bit, count, entries in [(0, 105, 990), (1, 75, 399)]:
            path = list(stages(bit))
            self.assertEqual(len(path), count)
            self.assertEqual(sum(len(s) for _, _, s in path), entries)
        out = io.StringIO()
        with redirect_stdout(out):
            emit()
        module = Path(__file__).resolve().parents[3] / "Rule30" / "CouplerStationTable.lean"
        self.assertIn(out.getvalue().strip(), module.read_text())

    def test_arbitrary_tail_obstruction(self):
        for backend in ("auto", "python"):
            self.assertEqual([natural(m, 0x3d9, backend) for m in range(8)], [None]*8)
            self.assertEqual([natural(m, 0x807, backend) for m in range(8)],
                             [143, 156, 156, 156, 247, 247, 208, 156])
