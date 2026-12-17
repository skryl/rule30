from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll.overview.penta_toll import ANCHOR
from research.penta_toll_swift.overview.penta_toll_swift import KEYS, PACKETS, PAIR, halfway, triple
from research.penta_toll_swift.hold.penta_toll_swift_hold import EXAMPLE, LENGTH, TRIT, dest, header, install, mode, replay


class HoldHeaderTests(unittest.TestCase):
    def test_every_pair_and_group_position(self):
        for name, toggle, enabled, j, q, b in product(PAIR, range(2), range(2),
                                                     range(3), range(2), range(2)):
            card = name, toggle, enabled
            program = (card,)*3
            head, chart = header(j, card)
            i = 2*q+b
            self.assertEqual((PACKETS[chart[i]] >> 4) & 1, b)
            if j:
                self.assertNotEqual(chart[i], 2)
            m = mode(card)
            middle = halfway(m)[i]
            self.assertEqual(middle == 2, bool(name == "stop" and enabled and b and not q))
            x = KEYS[head][0] | (PACKETS[chart[i]] << 19)
            y = KEYS[PAIR[m][1]][0] | (PACKETS[middle] << 19)
            for t in range(8):
                if t == 5:
                    early = (x >> 13) & 1
                x ^= x >> 1 | x >> 2
                y ^= y >> 1 | y >> 2
            lamps = f"{early}{x >> 10 & 1}{y >> 10 & 1}"
            self.assertEqual(lamps, triple(name, q, enabled*b))
            self.assertNotEqual(dest(j, program)[i], 2)

    def test_invalid(self):
        for program in ((), EXAMPLE[:1], (("invalid", 0, 0),)*3, (("stop", 1, 2),)*3):
            with self.assertRaises(ValueError):
                install(program=program)
        with self.assertRaises(ValueError):
            install("02")


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class HoldRawTests(unittest.TestCase):
    def test_retain_and_use(self):
        # The single change is at site 9. On the high run the phase
        # toggles twice. The final use reports after both changes.
        high = replay("00")
        low = replay("01", full=False)
        self.assertEqual(high[1:], ("011001", "000111", "000111",
                                    "0"*9+"111010001", (5*LENGTH+ANCHOR,)))
        self.assertEqual(low[1:], ("000001", "000000", "000000", "0"*18, ()))
        # A separate intervention at the one physical pickup reverses
        # all three reads, even though the raw eastern tail is unchanged.
        off = replay("00", full=False, flip=1)
        self.assertEqual(off.east[2], high.east[2])
        self.assertEqual(off[2:], low[2:])

    def test_trit(self):
        # A high at slot 3 persists while the first two slots are
        # disabled. The only logical admission happens in slot 5.
        high = replay("00", TRIT)
        self.assertEqual(high[1:], ("011001", "000111", "000001",
                                    "0"*17+"1", (5*LENGTH+ANCHOR,)))


if __name__ == "__main__":
    unittest.main()
