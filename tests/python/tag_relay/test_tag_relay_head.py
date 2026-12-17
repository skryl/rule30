"""Observe original digits without losing the three independently held words."""

from itertools import product
import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import ARRIVE, LAND, load
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.tag_relay.head.tag_relay_head import (
    ADMIT, BOOKS, PERIOD, PIN, RULES, TAPES, active, commands, mode, old, replay, seed, source,
)
from research.tag_relay.stock.tag_relay_stock import ANCHOR


class Source(unittest.TestCase):
    def test_old_material_and_feedback(self):
        for free in ("", "01", "10", "11", "010011"*7):
            end = len(seed("000", free))
            outcomes = []
            for i in range(8):
                abc = f"{i:03b}"
                tapes = source(abc, free, 23)
                outcomes.append(tapes[end])
                self.assertEqual("".join(w[0] for w in tapes[:end]), seed(abc, free))
                self.assertEqual(tapes[end], "".join(a for a, b in zip(RULES, abc) if b == "1"))
                if i in (1, 7):
                    self.assertNotIn("", tapes)
                    self.assertEqual(set(tapes[end+8::3]), {"1"})
                else:
                    self.assertEqual(tapes.index(""), end+(0, 0, 2, 7, 2, 7, 13, 0)[i])
                for j in range(3):
                    alt = source(abc, free, 23, flip=j)
                    other = source(f"{i ^ (4 >> j):03b}", free, 23)
                    self.assertEqual(alt[j+1:], other[j+1:])
            self.assertEqual(len(set(outcomes)), 8)
            self.assertEqual(outcomes[7], "1101001")
            for j in range(end+8, end+36, 3):
                self.assertEqual(source("111", free, 23, flip=j).index(""), j+1)

    def test_schedule(self):
        x, y = commands("01"), commands("11")
        self.assertEqual([i for i, (a, b) in enumerate(zip(x, y)) if a != b], [3])
        self.assertEqual(len(x), 22)
        self.assertTrue(all(len(z) == len(LAND)+792 for z in x+y))
        self.assertEqual(len({active(i)[:-189] for i in range(12)}), 1)
        self.assertEqual(len({active(i) for i in range(12)}), 12)
        self.assertEqual(len([w for w in BOOKS[0] if w is not None]), 8)

    def test_errors(self):
        for abc, free in (("11", ""), ("011", "1"), ("110", "12")):
            with self.assertRaises(ValueError):
                source(abc, free)
        for q in (3, 10, 12, 17):
            with self.assertRaises(ValueError):
                source("111", flip=q)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "requires orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def crossing(self, qs, i, flip=False):
        tape = load(qs[len(LAND):], "", "auto")
        row = Row(tape+packet(ARRIVE[i]), 4752-len(tape), right="10110")
        date = ADMIT-59241
        edit = (date, PIN) if flip else None
        _, (bit, result) = sample(row, [(date, PIN, 1), (PERIOD-59241, 0, 11)], flip=edit)
        j = int(result[4]+result[6:8], 2)
        self.assertTrue(result.startswith(packet(j)))
        return int(bit), j

    def test_old_contacts(self):
        for i, b in product(range(8), range(2)):
            self.assertEqual(self.crossing(old(b), i), (b, i))

    def test_active_contacts(self):
        for k in (*range(11), 12):
            before = BOOKS[k] if k < len(BOOKS) else TAPES
            after = BOOKS[k+1] if k+1 < len(BOOKS) else TAPES
            for i, flip in product(range(8), (False, True)):
                w = before[i ^ (4 if flip else 0)]
                if w is None:
                    expected = 4
                else:
                    target = w[1:]+(RULES[(k+3) % 6] if w.startswith("1") else "")
                    expected = after.index(target if target in after else w[1:])
                self.assertEqual(self.crossing(active(mode(k)), i, flip), (int(i < 4), expected))

    @unittest.skipUnless(os.getenv("TAG_HEAD_FULL"), "set TAG_HEAD_FULL=1 for full columns")
    def test_column(self):
        base = replay("111", "11")
        self.assertEqual(base.alarms, ())
        stop = replay("111", "11", flip=17)
        self.assertEqual(stop.alarms, (22*PERIOD+ANCHOR,))
        self.assertEqual(stop.marks, tuple(k*PERIOD+ANCHOR for k in range(18, 23)))


if __name__ == "__main__":
    unittest.main()
