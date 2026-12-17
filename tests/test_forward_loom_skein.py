import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.scan.forward_loom_braid_scan import rule110
from research.forward_loom.skein.forward_loom_skein import (
    MOVE, ORDER, SEED, STRIDE, boot, reference, replay, ring, stream,
)
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import packet
from research.general.orbits.orbits import EXE


class SkeinTests(unittest.TestCase):
    def test_all_phases(self):
        self.assertEqual(len(ORDER), 23)
        self.assertEqual(sorted(MOVE), list(range(9)))
        for phase in range(9):
            phases, alarms = reference(phase, 16)
            self.assertEqual(phases[23], MOVE[phase])
            self.assertEqual(phases[23*8], phase)
            self.assertEqual(alarms, tuple(STRIDE*k+197544 for k in range(16) if phase == 1))
            values = stream(phase, 17)
            for k in range(16):
                for j in (0, 7, 10, 15):
                    self.assertEqual(packet(phases[23*k+j])[7], values[k])
            for k in range(13):
                self.assertEqual(int(values[k+4]), rule110(*map(int, values[k:k+3])))

    def test_ring(self):
        self.assertEqual({stream(i, 3) for i in SEED}, {format(i, "03b") for i in range(8)})
        for i in range(9):
            for n in range(16):
                before = ring(i, n)
                after = ring(i, n+1)
                for j in range(8):
                    self.assertEqual(int(after[j]), rule110(int(before[j-1]), int(before[j]),
                                                           int(before[(j+1) % 8])))

    def test_contacts(self):
        for edit, triple, answer in ((None, "111", "0"), ("a", "011", "1"),
                                     ("b", "101", "1"), ("c", "110", "1")):
            phases, alarms = reference(0, 4, edit)
            self.assertFalse(alarms)
            self.assertEqual("".join(packet(phases[k])[7] for k in (0, 30, 56)), triple)
            self.assertEqual(packet(phases[92])[7], answer)

    def test_boot(self):
        for n in range(4, 8):
            labels = set()
            for bits in map("".join, product("01", repeat=n)):
                i = boot(bits)
                labels.add(i)
                self.assertEqual(i == 1, bits.endswith("000"))
                self.assertEqual(int(packet(i)[7]), rule110(*map(int, bits[-4:-1])))
                self.assertEqual(1-int(packet(i)[4]), rule110(*map(int, bits[-3:])))
            self.assertEqual(len(labels), 9)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native replay")
    def test_stop(self):
        p = replay(0, 1)
        q = replay(0, 1, "stop")
        self.assertEqual((p.samples, q.samples), ("11", "10"))
        self.assertEqual((p.alarms, q.alarms), ((), (197544,)))
        self.assertEqual(p.column[198030], "1")
        self.assertEqual(q.column[198030], "0")
        self.assertEqual(p.column[:198030]+p.column[198031:], q.column[:198030]+q.column[198031:])

    def test_errors(self):
        for args in ((9, 2), (0, 0), (1, 2, "a"), (0, 2, "c"), (0, 4, "x")):
            with self.assertRaises(ValueError):
                replay(*args)


if __name__ == "__main__":
    unittest.main()
