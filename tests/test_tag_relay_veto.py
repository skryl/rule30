"""A stationary record of the generated mark on the QueueVeto inputs."""

from itertools import product
import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import ARRIVE, LAND, load
from research.general.orbits.orbits import EXE, sample
from research.queue_veto.overview.queue_veto import pair
from research.general.rule30.rule30 import Row
from research.tag_relay.veto.tag_relay_veto import (
    ADMIT, ANCHOR, MARK, MASKS, PERIOD, PIN, contact, program, replay, seed, source,
)


class Veto(unittest.TestCase):
    def test_clock_family(self):
        for m in (1, 7, 40, 533):
            low, high = pair(m)
            x, y = [i for i, (a, b) in enumerate(zip(low, high)) if a != b]
            r, s = (x-15)//5, (y-x-5)//5
            self.assertEqual((seed("10", r, s), seed("01", r, s)), (low, high))

    def test_all_assignments(self):
        for bits, r, s in product(("00", "01", "10", "11"), (0, 2), (0, 7)):
            w, flag = source(bits, r, s, 30)
            n = len(w[0])
            self.assertEqual([k for k, t in enumerate(w) if t.startswith("1") and k % 5 == 4],
                             [n+4] if bits == "01" else [])
            self.assertEqual([k for k, b in enumerate(flag) if b],
                             list(range(n+5, len(flag))) if bits == "01" else [])
            if bits in ("01", "10"):
                self.assertEqual(set(w[n+5::5]), {"00100"})
                self.assertFalse(any(source(bits, r, s, 30, flip=n+7)[1][n+8:]))
            for i, bit in ((15+5*r, 0), (n-5, 1)):
                alt = "".join(str(int(d) ^ (j == bit)) for j, d in enumerate(bits))
                changed, status = source(bits, r, s, 30, flip=i)
                other, reference = source(alt, r, s, 30)
                self.assertEqual(changed[i+1:], other[i+1:])
                self.assertEqual(status, reference)

    def test_length(self):
        self.assertEqual(len(program(1, 3, 4)), 54)
        with self.assertRaises(ValueError):
            source("01", flip=26)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "requires orbit_fast and preload_fast")
class Raw(unittest.TestCase):
    def test_all_local_edits(self):
        post = ("01230123", "44446557", "22224563", "33334563", "45633363", "66664533")
        for k in range(6):
            west = load(contact(k)[len(LAND):], "", "auto")
            date = ADMIT-59241
            for i, edit in product(range(8), (False, True)):
                row = Row(west+packet(ARRIVE[i]), 4752-len(west), right="101101")
                _, (bit, cells) = sample(row, [(date, PIN, 1), (PERIOD-59241, 0, 11)],
                                         flip=(date, PIN) if edit else None)
                self.assertEqual(int(bit), (MASKS[k] >> (i^4)) & 1)
                label = int(post[k][i % 4+4*(1 ^ int(bit) ^ edit)])
                self.assertTrue(cells.startswith(packet(label)))

    @unittest.skipUnless(os.getenv("TAG_VETO_FULL"), "set TAG_VETO_FULL=1 for whole columns")
    def test_full(self):
        quiet, loud = replay("10"), replay("01")
        self.assertEqual(quiet.fired, ())
        self.assertEqual(loud.fired, tuple(k*PERIOD+ANCHOR for k in range(30, 36)))
        self.assertEqual([t for t, (x, y) in enumerate(zip(quiet.sensor, loud.sensor)) if x != y],
                         [k*PERIOD+MARK for k in range(30, 36)])


if __name__ == "__main__":
    unittest.main()
