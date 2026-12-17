"""Read both stations and all intermediate arithmetic from the actual row."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.three_transfer.double_tape_three_transfer import transfer
from research.general.orbits.orbits import EXE


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class TransferTest(unittest.TestCase):
    def test_transfer(self):
        for x, y in ((0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (65537, 256)):
            t = transfer(x, y, full=False)
            self.assertEqual(t.x.word("opened"), x)
            self.assertEqual(t.y.word("opened"), y)
            self.assertEqual(t.request, min(x, 2))
            self.assertEqual(t.y.entries[0].before, (1, 0, 2)[t.request])
            self.assertEqual(t.y.entries[0].tick, t.x.entries[-1].tick+14646)
            self.assertEqual(t.date, 14646*(len(t.x.entries)+len(t.y.entries))+9292)
            self.assertEqual(t.hits(), [t.date] if min(x, 2) <= y else [])
            for bank, amount, steps in ((t.x, x, 2), (t.y, y, min(x, 2))):
                n = 1 << sum(e.width for e in bank.entries)
                self.assertEqual(bank.word("middle"), (amount-(steps == 2)) % n)
                self.assertEqual(bank.word("output"), (amount-steps) % n)
                remaining = bank.word("output") if bank.entries[-1].after == 2 else 0
                self.assertEqual(remaining, max(0, amount-steps))
            if y >= 2:
                mask = (1 << sum(e.width for e in t.y.entries))-1
                self.assertEqual(mask ^ t.y.word("output"), (mask ^ y)+min(x, 2))

    def test_entry(self):
        one = transfer(1, 1, state=0)
        both = transfer(1, 1)
        first, second = one.x.board.row, both.x.board.row
        self.assertEqual(first.start, second.start)
        self.assertEqual(first.left, second.left)
        self.assertEqual(first.right, second.right)
        self.assertEqual([first.start+j for j, (a, b) in enumerate(
            zip(first.data, second.data)) if a != b], [-2])
        self.assertEqual((one.request, both.request), (2, 1))
        self.assertEqual(one.hits(), [])
        self.assertEqual(both.hits(), [38584])

    def test_interventions(self):
        h = transfer(1, 1, width_x=9)
        self.assertEqual((h.request, h.y.word("output"), h.hits()), (1, 0, [53230]))
        for j in range(9):
            for write in (1, 2):
                k = transfer(1, 1, width_x=9, edit=(j, write))
                self.assertEqual(k.x.board, h.x.board)
                self.assertEqual(k.x.word("output"), (1 << j)-1)
                self.assertEqual(k.y.word("opened"), 1)
                self.assertEqual((k.request, k.y.word("output")), (2, 255))
                if j in (0, 8):
                    self.assertEqual(k.hits(), [])
        with self.assertRaises(ValueError):
            transfer(1, 1, width_x=9, edit=(9, 1))

    def test_relay(self):
        a = transfer(1, 256, width_x=9, full=False)
        b = transfer(1, 256, width_x=9, edit=(8, 2), full=False)
        self.assertEqual(a.y.board, b.y.board)
        self.assertEqual((a.request, b.request), (1, 2))
        self.assertEqual((a.y.word("output"), b.y.word("output")), (255, 254))
        for t in (a, b):
            self.assertEqual(t.y.word("opened"), 256)
            self.assertEqual(t.hits(), [t.date])


if __name__ == "__main__":
    unittest.main()
