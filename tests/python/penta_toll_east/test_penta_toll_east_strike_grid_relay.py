"""Every stored/fresh pair may write either bit or request stop."""

from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll_east.strike_grid_relay.penta_toll_east_strike_grid_relay import (
    HEADER, PHASE, occupied_packet, replay, route, table,
)


class StrikeGridRelay(unittest.TestCase):
    def test_all_tables(self):
        self.assertEqual(set(HEADER), set(range(5)))
        for outcomes in product("01-", repeat=4):
            mapping = table("".join(outcomes))
            self.assertEqual(mapping[HEADER[0]], 3)
            for a, b in product(range(2), repeat=2):
                out = outcomes[2*a+b]
                i = occupied_packet(str(a), b)
                self.assertEqual(mapping[HEADER[i]], "01-".index(out))
                for raw in range(2):
                    label = 2*raw if out == "-" else 3+int(out)
                    first, second, final = route(label)
                    self.assertNotEqual(first, 0)
                    self.assertNotEqual(second, 0)
                    self.assertEqual(final, PHASE[0 if out == "-" else 3+int(out)])
        self.assertEqual(route(1), (0, 0, PHASE[0]))
        with self.assertRaises(ValueError):
            replay(())
        with self.assertRaises(ValueError):
            replay(("10",))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_feedback(self):
        slots = replay(("1110", "01--"))[1]
        self.assertEqual([s.state for s in slots], list("000111-"))
        self.assertEqual(slots[2].fresh, slots[0].raw)
        self.assertEqual(slots[5].fresh, slots[4].raw)
        self.assertEqual([s.pulse for s in slots], [False]*6+[True])


if __name__ == "__main__":
    unittest.main()
