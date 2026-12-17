import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.cyclic.scan_horn.cyclic_scan_horn import (ANCHOR, AUX, MARK, TICKS, dates, delete, move, phase,
                              positions, replay, tape)
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ALTERNATE, ARRIVE, OPS, advance, expand, packet
from research.general.orbits.orbits import EXE


class HornTests(unittest.TestCase):
    def test_transition_tables(self):
        for p, q, ab in product(range(5), range(5), ("00", "01", "10", "11")):
            data = tape(p, q, ab)
            early, late = dates(p, q)
            for j in range(late+6):
                s = phase(p, q, ab, j)
                self.assertEqual(not data, s == 4)
                self.assertEqual(not data, ab[0] == "0" and j >= (late if ab[1] == "1" else early))
                cells = "00001"+"01"+packet(s)
                raw = "".join(cells[i+7] for i in positions(p, q, j))
                self.assertEqual(raw, data[:4] if data else "0000")
                if 2 <= j < early:
                    self.assertEqual(cells[12]+cells[14], ab)
                for r, op in enumerate(move(p, q, j)):
                    pre, post, alt = AUX[op] if op in AUX else (*OPS[op], op == 8)
                    i = advance(pre, s)
                    marked = len(expand(pre)) == 5 and i == 0
                    self.assertEqual(marked, not data and r == 0)
                    s = advance(post, (ALTERNATE if alt else ARRIVE)[i])
                self.assertEqual(s, phase(p, q, ab, j+1))
                data = delete(data)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(-1, 1, "01")
        with self.assertRaises(ValueError):
            replay(1, 0, "11", edit=1)
        with self.assertRaises(ValueError):
            replay(1, 0, "10", edit=2)
        with self.assertRaises(ValueError):
            replay(1, 1, "11", edit=7)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_all_tick_interventions(self):
        early = replay(1, 0, "00")
        late = replay(1, 0, "01", right="101100")
        live = replay(1, 0, "11")
        self.assertEqual(early.heads, ("0010", "0010", "0010", "0000", "0000", "0000", "", ""))
        self.assertEqual(late.heads, ("0001", "0010", "0010", "0010", "0000", "0000", "0000", ""))
        self.assertEqual(live.heads[3:5], ("0010", "1000"))
        self.assertEqual(early.alarms, (6*TICKS+ANCHOR, 7*TICKS+ANCHOR))
        self.assertEqual(late.alarms, (7*TICKS+ANCHOR,))
        self.assertEqual(live.alarms, ())
        for j, trace in ((6, early), (7, late)):
            differences = [i for i, (a, b) in enumerate(zip(trace.column, live.column)) if a != b]
            self.assertEqual(differences, [k*TICKS+MARK for k in range(j, 8)])
        for ab in ("00", "11"):
            swapped = replay(1, 0, ab, edit=2)
            self.assertEqual(swapped.heads[2:], late.heads[2:])
            self.assertEqual(swapped.alarms, late.alarms)
            self.assertEqual(swapped.column, late.column)


if __name__ == "__main__":
    unittest.main()
