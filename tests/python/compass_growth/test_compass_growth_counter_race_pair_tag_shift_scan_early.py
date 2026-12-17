import unittest

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import block, encode, tape
from research.compass_growth.counter_race_pair_tag_shift_scan_early.compass_growth_counter_race_pair_tag_shift_scan_early import PATTERN, observe, replay, veto
from research.general.orbits.orbits import first


def diffs(u, v):
    return {i+3 for i, (a, b) in enumerate(zip(u, v)) if a != b}


class TestEarly(unittest.TestCase):
    def test_next_row(self):
        for n in (0, 1, 2):
            b = block(n)
            run = replay(n)
            s = 44*b-9
            self.assertEqual(run.first, s)
            self.assertEqual(first(encode(tape(n)), PATTERN, s+100, site=6)[1], s)
            self.assertEqual(len(run.commands), 8*b)
            self.assertEqual(len(run.outputs), 4*b)
            self.assertEqual(run.rows[-1][3:], PATTERN)
            self.assertEqual(run.commands[s-1].tape, "0")
            self.assertEqual(run.outputs[s].tape, "")
            self.assertEqual(run.consumed[-1], (s-1, "0", (s-13, 1)))
            self.assertFalse(any(observe(row)[2] for row in run.rows[:-1]))

    def test_marked_orbits(self):
        for n in range(3):
            for k in range(n+1):
                run = replay(n, k, laps=32)
                self.assertIsNone(run.first)
                self.assertEqual(len(run.commands), 4*block(k)+2)
                self.assertFalse(run.outputs)
                self.assertEqual(run.commands[0].tape, tape(n, k))
                self.assertFalse(any(observe(row)[2] for row in run.rows))

    def test_first_and_last_opportunities(self):
        for n in (0, 1):
            b = block(n)
            base = replay(n)
            for i in (0, 1, 2*b-1, 2*b, 4*b-2, 4*b-1):
                t = 11*i+1
                run = replay(n, admit=i, laps=40)
                self.assertEqual(base.rows[:t], run.rows[:t])
                self.assertEqual(diffs(base.rows[t], run.rows[t]), {8, 10})
                self.assertEqual(diffs(base.rows[t+1], run.rows[t+1]), {8, 11})
                self.assertEqual(run.commands[t].tape, "1"+base.commands[t].tape)
                self.assertEqual(run.outputs[t+1].tape, "010"+base.outputs[t+1].tape)
                self.assertEqual(run.outputs[t+1].east, base.outputs[t+1].east)
                self.assertEqual(run.consumed[2*i+1], (t, "1", (-2, 0)))
                self.assertEqual(run.consumed[2*i+2], (t+10, "0", base.consumed[2*i+1][2]))
                self.assertIsNone(run.first)
                self.assertEqual(first(encode(tape(n)), PATTERN, len(run.rows)-1, site=6,
                                       flips=((t, 8), (t, 10)))[1], None)

    def test_last_generated_zero_still_consumed(self):
        run = replay(0, admit=43, laps=8)
        self.assertEqual(run.commands[474].tape, "10")
        self.assertEqual(run.outputs[475].tape, "010")
        self.assertEqual(run.consumed[88:91],
                         ((484, "0", (462, 1)), (485, "1", (474, 0)), (495, "0", (474, 1))))

    def test_one_copy_veto(self):
        for n in (0, 1, 2):
            row = veto(n)
            self.assertFalse(observe(row)[2])
            self.assertEqual(row[11-3], "1")
            self.assertEqual(diffs(row, replay(n).rows[-1]), {9, 11})

    def test_backend_agreement(self):
        self.assertEqual(replay(0, admit=43, backend="python"), replay(0, admit=43))
        self.assertEqual(veto(0, "python"), veto(0))

    def test_bad_inputs(self):
        for i in (-1, 44):
            with self.assertRaises(ValueError):
                replay(0, admit=i)
        with self.assertRaises(ValueError):
            replay(0, marker=0, admit=0)
        with self.assertRaises(ValueError):
            observe("0"*11)


if __name__ == "__main__":
    unittest.main()
