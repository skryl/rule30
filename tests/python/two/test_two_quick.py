import unittest

from research.two.quick.two_quick import State, debit_y, replay, seed, tape, verify


class QuickTest(unittest.TestCase):
    def test_source_instructions_and_signals(self):
        for x, y in ((0, 0), (0, 1), (1, 0), (2, 0), (1, 2), (2, 2), (3, 4)):
            with self.subTest(x=x, y=y):
                row = seed(x, y)
                slots = 8+13*x+3*max(0, y-1)
                self.assertEqual(len(tape(x, y)), slots)
                self.assertEqual(len(row.data), 26+4290*slots)
                date = 240*(slots-1)+77
                for edit in (False, True):
                    trace = replay(row, 0 if edit else None)
                    path = verify(trace, x, y, edit)
                    self.assertEqual(path[0], (0, State("start", x, y)))
                    halt = (x+y) % 2 == int(edit)
                    self.assertEqual(trace.frames, ((date+1, int(halt)),))
                    self.assertEqual(trace.alarms, (date,) if halt else ())
                    end = "stop" if halt else "sink"
                    self.assertEqual(path[-1], (date-66, State(end, 0, 0)))

    def test_branch_disparity_and_reunion(self):
        for x, y in ((0, 1), (2, 0), (3, 1), (3, 4)):
            row = seed(x, y)
            a, b = replay(row), replay(row, 0)
            ordinary, edited = dict(verify(a, x, y)), dict(verify(b, x, y, True))
            for i in range(x+1):
                t = 240+480*i
                self.assertEqual(ordinary[t].x, x-i)
                self.assertEqual(edited[t].x, x-i)
                self.assertEqual(abs(ordinary[t].y-edited[t].y), 2*i+1)
            first = 480*(1+2*x+max(0, y-1))
            for i in range(2*x+1):
                t = first+720*i
                self.assertNotEqual(debit_y(a.rows, t), debit_y(b.rows, t))
            last = first+720*(2*x+1)
            self.assertEqual(debit_y(a.rows, last), 1)
            self.assertEqual(debit_y(b.rows, last), 1)

    def test_every_silent_write_controls_one_bit(self):
        x, y = 1, 2
        row = seed(x, y)
        clean = replay(row)
        for slot in range(len(tape(x, y))-1):
            other = replay(row, slot)
            changes = [i for i, (p, q) in enumerate(zip(clean.column, other.column)) if p != q]
            self.assertEqual(changes, [clean.frames[0][0]])
            self.assertNotEqual(clean.alarms, other.alarms)

    def test_single_edit_at_final_debit(self):
        row = seed(1, 1)
        t = len(tape(1, 1))-2
        a, b = replay(row, backend="python"), replay(row, t, backend="python")
        self.assertEqual(a.frames[0][1], 1)
        self.assertEqual(b.frames[0][1], 0)
        self.assertEqual(a.column[:240*t+60], b.column[:240*t+60])

    def test_errors(self):
        with self.assertRaises(ValueError):
            seed(-1, 0)
        with self.assertRaises(ValueError):
            replay(seed(0, 0), 7)
        with self.assertRaises(ValueError):
            replay(seed(0, 0), extra=-1)


if __name__ == "__main__":
    unittest.main()
