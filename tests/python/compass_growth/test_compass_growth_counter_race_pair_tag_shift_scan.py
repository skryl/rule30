import unittest

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import PROGRAM, block, encode, tape
from research.compass_growth.counter_race_pair_tag_shift_scan.compass_growth_counter_race_pair_tag_shift_scan import Window, decode, replay, written
from research.general.orbits.orbits import sample


class TestShiftScan(unittest.TestCase):
    def test_every_unmarked_command(self):
        for n in (0, 1, 2):
            b = block(n)
            run = replay(n)
            expected = list(PROGRAM.states(tape(n), 8*b))
            self.assertEqual(len(run.commands), 8*b+1)
            for i, (t, r) in enumerate(run.commands):
                self.assertEqual(t, 11*(i//2)+i % 2)
                self.assertEqual(r.tape, expected[i][1])
                self.assertEqual(r.pairs, 2*b-(i+1)//4)
                self.assertIsNone(r.west)
            self.assertEqual([r.tape for t, r in run.commands[-3:]], ["10", "0", ""])
            self.assertEqual(run.commands[-1][1].east, 11)

    def test_pending_generated_pairs(self):
        for n in (0, 1):
            a = replay(n)
            b = replay(n, n)
            i = 4*block(n)
            self.assertEqual(a.commands[i][1].tape, "10"*block(n))
            self.assertEqual(b.commands[i][1].tape, "0"+"10"*block(n))
            self.assertEqual(b.commands[i+1][1].tape, "10"*block(n))
            self.assertEqual(b.outputs[-1][1].tape, "0"+"10"*block(n))
            self.assertEqual(b.outputs[-1][2].tape, "10"*block(n))
            self.assertEqual(b.outputs[-1][1], a.outputs[block(n)][2])

    def test_approach(self):
        for n in (0, 1, 2):
            for k in range(n+1):
                c = block(k)
                run = replay(n, k)
                self.assertEqual(len(run.commands), 4*c+2)
                self.assertEqual(run.outputs[0][0], 22*c+2)
                self.assertEqual(run.commands[0][1].tape, tape(n, k))
                for i, (t, r) in enumerate(run.commands[:4*c]):
                    self.assertEqual(r.west, 9-22*c+t)
                    self.assertEqual((9-r.west)//11, 2*c-(i+1)//2)
                self.assertEqual([r.west for _, r in run.commands[-4:]], [-2, -1, None, None])

    def test_output_discrepancy_is_separate_from_site_11(self):
        for n in (0, 1, 3):
            run = replay(n)
            self.assertEqual(len(run.outputs), 2*block(n))
            for j, (t, r, v) in enumerate(run.outputs):
                a = 2*block(n)-j
                self.assertEqual(t, 22*j+2)
                self.assertEqual((r.tape, v.tape), ("10"*a, "0"+"10"*a))
                self.assertEqual(v.east, r.east)
                self.assertLessEqual(11*a+8, r.east)
                self.assertLess(r.east, 11*a+13)

    def test_short_windows_and_idle_ticks(self):
        _, (data,) = sample(encode(tape(0)), [(0, 3, 20)])
        with self.assertRaises(IndexError):
            decode(Window(3, data))
        with self.assertRaises(ValueError):
            decode(Window(3, "0"*20))
        _, (data,) = sample(encode(tape(0)), [(244, 11, 140)])
        z = Window(11, data)
        self.assertEqual(written(z).pairs, 11)
        with self.assertRaises(IndexError):
            written(Window(11, data[:119]))

    def test_backend_agreement(self):
        self.assertEqual(replay(0, 0, "python"), replay(0, 0, "auto"))


if __name__ == "__main__":
    unittest.main()
