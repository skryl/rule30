"""Generated-pair overwrites, including the difference between zero and empty."""

from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll_east.strike_grid_write.penta_toll_east_strike_grid_write import (
    PHASE, TAILS, WORDS, action, flight, packet, replay, script,
)


class StrikeGridWrite(unittest.TestCase):
    def test_routes(self):
        for command in TAILS:
            for queue, raw in product(WORDS, (0, 1)):
                label = {"": 1, "0": 4, "1": 3, "11": 2*raw}[queue]
                first, second, last = flight(label, command)
                self.assertEqual(first == 0, queue == "")
                self.assertEqual(second == 0, queue == "")
                new = action(command, queue, raw)
                self.assertEqual(last, PHASE[packet(new, False, False)])
                if queue == "11":
                    self.assertEqual(new, command[1+raw])
                elif queue == "1":
                    self.assertEqual(new, "11")
                elif queue == "0":
                    self.assertEqual(new, "11" if command[0] == "1" else "")
                else:
                    self.assertFalse(new)

    def test_stream(self):
        for n in range(9):
            for letters in product("01", repeat=n):
                payload = "".join(letters)
                for j in range(n+2):
                    for raw in (0, 1):
                        c = script(payload, 2*j)
                        w = action(c, "11", raw)
                        self.assertEqual(w, payload[j] if j < n else str(raw))
                        self.assertEqual(action(script(payload, 2*j+1), w, raw), "11")
                        self.assertFalse(action(c, "", raw))
                        self.assertEqual(action("001", str(raw), 1-raw), "11" if raw else "")
        with self.assertRaises(ValueError):
            replay("1", payload="1", consume=True)
        with self.assertRaises(ValueError):
            action("00", "", 0)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_packets(self):
        a = replay("1", 7, payload="01")[1]
        self.assertEqual([s.before for s in a[:6]], ["1", "11", "0", "11", "1", "11"])
        self.assertEqual(a[6].before, str(a[5].raw))
        self.assertFalse(any(s.pulse for s in a))
        b = replay("0", 2, payload="01")[1]
        self.assertEqual([s.before for s in b], ["0", ""])
        self.assertTrue(b[1].pulse)
        c = replay("1", 4, consume=True)[1]
        self.assertEqual(c[2].before, str(c[1].raw))
        self.assertFalse(c[2].pulse)
        self.assertEqual(c[3].pulse, not c[1].raw)


if __name__ == "__main__":
    unittest.main()
