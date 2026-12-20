"""A 17-tick bridge into the stationary half-adder."""

from itertools import product
import unittest

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_epoch_station as station
from research.general.grid_revisit import grid_revisit_phase_fork_wake_table as table
from research.hidden_tile.follow.hidden_tile_follow_phase import tick
from research.general.orbits.orbits import EXE


class Station(unittest.TestCase):
    def test_bridge(self):
        for d, s, c in product(range(2), repeat=3):
            east = table.receiver()[0][25] if s else (0x151011d0d480, 0x1c1038d480)[c]
            v = station.SEED[d] + (east << 36)
            for t in range(17):
                self.assertEqual(v & 3, station.EDGE[d] >> (2*t) & 3)
                v = tick(v)
            self.assertEqual(v & 0xffffff, (0xaa5eb6, 0xaab6b6)[s ^ d])

    def verify(self, a, b, c, ops, *, d=1, r=0, flip=False, closed=False):
        z = station.replay(a, b, c, ops, d=d, r=r, flip=flip, closed=closed,
                           extra=192 if closed else 0)
        k = 135*r+sum(x != y for x, y in zip(a, b))
        self.assertEqual(z.countdown, "1"*k+"0")
        self.assertEqual(z.payload, c)
        self.assertEqual(z.live, int(k > 0) ^ d)
        state = 1 ^ z.live ^ flip
        bits, carries, reports = [str(state)], [], []
        for i, op in enumerate(ops):
            carry = state & int(op)
            carries.append(str(carry))
            if carry:
                reports.append(z.first+96*i+24)
            state ^= int(op)
            bits.append(str(state))
        self.assertEqual(z.operands, ops)
        self.assertEqual(z.register, "".join(bits))
        self.assertEqual(z.carries, "".join(carries))
        self.assertEqual(z.reports, tuple(reports))

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_intervention(self):
        for d, flip in product(range(2), repeat=2):
            self.verify("1", "1", d, "1001110", d=d, flip=flip)
            self.verify("10", "01", d, "110110", d=d, flip=flip)
        self.verify("", "", 1, "00001", r=1)
        self.verify("", "", 0, "")

    @unittest.skipUnless(EXE.is_file() and station.PIN.is_file(), "needs both native runners")
    def test_closed(self):
        self.verify("1", "0", 1, "110110", closed=True)
        self.verify("1", "1", 0, "110110", closed=True)
        x = station.install("1", "0", 1, 0, 1, "110110", closed=True)
        y = station.install("1", "1", 0, 1, 1, "110110", closed=True)
        self.assertEqual(x.start, y.start)
        self.assertEqual((x.left, x.right), ("10", "0"))
        end = -4-station.epoch.start(1)-x.start
        self.assertEqual(x.data[:end], y.data[:end])


if __name__ == "__main__":
    unittest.main()
