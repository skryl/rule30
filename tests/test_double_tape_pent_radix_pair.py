import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.radix_pair.double_tape_pent_radix_pair import CYCLE, KEY, compare, controls, replay
from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR
from research.general.orbits.orbits import EXE


class PairTests(unittest.TestCase):
    def test_only_two_fields(self):
        base = controls("00")
        self.assertEqual(len(base), 486)
        for pair in CYCLE:
            expected = [(98+204*j, 1 << 14) for j, d in enumerate(pair) if d == "1"]
            self.assertEqual([(i, a ^ b) for i, (a, b) in enumerate(zip(base, controls(pair)))
                              if a != b], expected)

    def test_projections(self):
        pairs = compare("101", "01")
        self.assertEqual("".join(s[0] for s in pairs), "110000001100")
        self.assertEqual("".join(s[1] for s in pairs), "000010100000")
        self.assertEqual(compare("", ""), ())

    def test_validation(self):
        for bits, pairs, edits in (("01", CYCLE, []), ("010", (), []), ("101", ("0",), []),
                                   ("111", ("20",), []), ("010", CYCLE, [(0, 7)])):
            with self.assertRaises(ValueError):
                replay(bits, pairs, flips=edits)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class PairReplayTests(unittest.TestCase):
    def test_all_packets(self):
        for n in range(8):
            start = f"{n:03b}"
            a, b, c = map(int, start)
            for pair in CYCLE:
                u, v = map(int, pair)
                result = f"{c}{a ^ b ^ u}{c ^ v}"
                r = replay(start, (pair,), right="001011")
                self.assertEqual(r.packets, (start, result))
                self.assertEqual(r.pins[0], start+str(u)+result[1]+str(v)+result[2])

    def test_independent(self):
        for i in range(16):
            edits = [(0, 3+j) for j in range(4) if i & (1 << j)]
            r = replay("010", CYCLE[:2], flips=edits)
            a, b = 1 ^ (i & 1) ^ (i >> 1 & 1), 1 ^ (i >> 2 & 1) ^ (i >> 3 & 1)
            self.assertEqual(r.packets[1], f"0{a}{b}")
            self.assertEqual(r.commands[1], (KEY[0], KEY[a], KEY[b]))

    @unittest.skipUnless(os.getenv("RADIX_PAIR_FULL") == "1", "set RADIX_PAIR_FULL=1")
    def test_control_dates(self):
        program = (CYCLE*2)[:5]
        for slots, dates in (((), ()), ((4,), (4,)), ((3,), (4,)), ((6,), (2,)),
                             ((5,), (2,)), ((4, 6), (1,))):
            r = replay("010", program, flips=[(0, j) for j in slots], scan=True)
            self.assertEqual(r.starts, tuple(PERIOD*k+ANCHOR for k in dates))

    @unittest.skipUnless(os.getenv("RADIX_PAIR_FULL") == "1", "set RADIX_PAIR_FULL=1")
    def test_raw(self):
        r = replay("010", ("00", "00", "00", "10", "00"), scan=True)
        self.assertEqual(r.starts, (4*PERIOD+ANCHOR,))
        quiet = replay("011", ("00", "00", "00", "10", "00"), scan=True)
        self.assertEqual(quiet.starts, ())

    @unittest.skipUnless(os.getenv("RADIX_PAIR_FULL") == "1", "set RADIX_PAIR_FULL=1")
    def test_compare(self):
        p = compare("11", "10")
        active = replay("010", p, scan=True)
        quiet = replay("111", p, scan=True)
        self.assertEqual(active.starts, (5*PERIOD+ANCHOR,))
        self.assertEqual(quiet.starts, ())
        self.assertEqual(active.packets[0::4], ("010",)*3)
        self.assertEqual(quiet.packets[0::4], ("111",)*3)


if __name__ == "__main__":
    unittest.main()
