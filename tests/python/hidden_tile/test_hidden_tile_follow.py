"""Check the local table directly, then replay the complete stationary alarm."""
from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.follow.hidden_tile_follow import TONE, install, record, replay


class HiddenFollow(unittest.TestCase):
    def test_literal_inputs(self):
        baseline = record(0, 0, 0, 0)
        for values, offsets in (
            ((1, 0, 0, 0), [76]),
            ((0, 1, 0, 0), [79, 80]),
            ((0, 0, 1, 0), [44, 47, 48]),
            ((0, 0, 0, 1), [10, 11, 12, 13, 15, 16]),
        ):
            diff = [i for i, (a, b) in enumerate(zip(baseline, record(*values))) if a != b]
            self.assertEqual(diff, offsets)
        with self.assertRaises(ValueError):
            record(0, 1, 0, 2)
        with self.assertRaises(ValueError):
            install(1, 0, 0, 0, n=148)

    def test_scalar_cones(self):
        for q, a, b, c in product(range(2), repeat=4):
            # Unrelated backgrounds are safe for these short, interior probes.
            row = Row(record(q, a, b, c), 0, "10", "11101")
            cells = list(row.cone(0, 81, 62))
            self.assertEqual([cells[t][j] for t, j in ((1, 81), (10, 58), (36, 52))],
                             [a, 1 - b, 1 - c])
            self.assertEqual(cells[62][62], q & (c if a else b))
            self.assertEqual("".join(str(cells[t][t] + 2 * cells[t][t+1]) for t in range(62)),
                             TONE)
            if not q:
                self.assertEqual(cells[17][18:82], cells[0][1:65])

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_all_alarms(self):
        for q, a, b, c in product(range(2), repeat=4):
            result = replay(q, a, b, c)
            self.assertEqual((result.address, result.entries), (a, (b, c)))
            answer = q & (c if a else b)
            self.assertEqual(result.output, answer)
            self.assertEqual(result.reports, (10274,) * answer)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_one_change(self):
        for a, b, c in product(range(2), repeat=3):
            expected = {"address": b if a else c, "first": c if a else 1 - b,
                        "second": 1 - c if a else b}
            for switch, answer in expected.items():
                result = replay(1, a, b, c, flip=switch, n=150)
                self.assertEqual(result.output, answer)
                self.assertEqual(result.reports, (10342,) * answer)


if __name__ == "__main__":
    unittest.main()
