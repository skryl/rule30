"""Live physical X test, changed Y command and causal data edit."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.debit.double_tape_pent_debit import bank, report
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two_feedback.five.two_feedback_five import PACKETS


class Local(unittest.TestCase):
    def test_packets(self):
        for v in range(4):
            op, = bank(v)
            self.assertEqual(op.period, 5501)
            for state in (2, 3):
                for pad in range(256):
                    z = PACKETS[state]+(pad << 8)
                    raw = 0
                    for i, c in enumerate(op.commands):
                        z = (z << 19) | c
                        if i % 5 == 2:
                            raw |= ((evolve(z, 6) >> 18) & 1) << (i//5)
                        z = evolve(z, 13)
                    self.assertEqual(raw, (v-(state == 2)) % 4)
                    self.assertEqual(PACKETS.index(z & 255), 2 if state == 2 and v == 0 else 3)

    def test_width(self):
        self.assertEqual([v.period for v in bank(4096)], [9151, 5501])
        self.assertEqual([v.digit for v in bank(4096, digit=1)], [1, 0])
        self.assertEqual(bank(0, [(2, 486)])[0].period, 9285)
        for plan in ([], [(0, 142)], [(1, 142)], [(2, -1)], [(2, 142)]):
            with self.assertRaises(ValueError):
                bank(4, plan)
        with self.assertRaises(ValueError):
            report(0, 0, left=[(2, 487)])
        with self.assertRaises(ValueError):
            report(0, 0, edit=(0, 5))
        with self.assertRaises(ValueError):
            report(1, 0, edit=(0, 4))


def combine(rows, field):
    total = 0
    for r in rows[::-1]:
        total = (total << r.width) + getattr(r, field)
    return total


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_two_registers(self):
        for x, y in ((0, 0), (1, 3), (4, 0), (12, 12), (63, 4)):
            for positive in (True, False):
                p, r = report(x, y, left=[(2, 142), (4, 161)],
                              right=[(2, 201), (2, 157)], positive=positive, full=False)
                self.assertEqual(r.armed, bool(x) == positive)
                self.assertEqual(r.hit, r.armed and not y)
                self.assertEqual(p.hits(), [p.date] if r.hit else [])
                self.assertEqual(combine(r.x, "source"), x)
                self.assertEqual(combine(r.x, "updated"), (x-1) % 64)
                self.assertEqual(combine(r.y, "source"), y)
                self.assertEqual(combine(r.y, "updated"), (y-r.armed) % 16)
                self.assertEqual(r.x[1].command, int(x % 4 != 0))
                self.assertEqual(r.y[0].pending, positive)
                self.assertEqual(r.y[0].command, not r.armed)

    def test_wide(self):
        p, r = report(4096, 0, full=False)
        self.assertEqual(r.x[0].packets, (2, 4)*6+(2,))
        self.assertEqual(combine(r.x, "updated"), 4095)
        self.assertEqual(p.hits(), [p.date])

    def test_written_command(self):
        for y in (0, 1, 4):
            p, r = report(3, y)
            z, v = report(3, y, edit="command")
            self.assertEqual(p.row, z.row)
            self.assertEqual(v.flip, (5644, -145))
            self.assertEqual(combine(v.y, "source"), y)
            self.assertEqual(combine(v.y, "updated"), y)
            self.assertNotEqual(combine(r.y, "updated"), y)
            self.assertEqual(p.hits(), [p.date] if y == 0 else [])
            self.assertEqual(p.hits(flip=v.flip), [])

    def test_from_data(self):
        plan = [(2, 142), (2, 151)]
        p, r = report(0, 0, left=plan)
        self.assertEqual((r.armed, p.date, p.hits()), (False, 23168, []))
        for i, gap in enumerate((142, 151)):
            for write in range(1, 5):
                z, v = report(0, 0, left=plan, edit=(i, write))
                self.assertEqual(z.row, p.row)
                self.assertEqual(v.flip, (r.x[i].tick+gap+159+write, -73-gap+write))
                self.assertEqual(v.x[i].returned, 1 if write == 1 else 2)
                self.assertTrue(all(b.command == 1 for b in v.x[i+1:]))
                self.assertEqual((v.armed, v.y[0].source, v.y[0].updated), (True, 0, 3))
                self.assertEqual(z.hits(flip=v.flip), [p.date])


if __name__ == "__main__":
    unittest.main()
