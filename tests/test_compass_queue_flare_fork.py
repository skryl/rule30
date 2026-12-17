import unittest
from itertools import product

from research.compass_queue.flare_fork.compass_queue_flare_fork import board, calibrate, replay, states


class ForkTest(unittest.TestCase):
    def test_loaded_program_and_clocks(self):
        self.assertEqual(calibrate()[1:7], (34, 24, 22, 20, 19, 16))
        self.assertEqual(states(1, 5), ((0, "1"), (136, "10"), (664, "010"),
                                        (760, "10"), (2872, "010"), (3256, "10")))
        self.assertEqual(states(0, 1), ((0, "0"), (24, "")))

    def test_one_input_cell(self):
        x, y = board(0), board(1)
        self.assertEqual([i for i in range(-200, 150) if x[i] != y[i]], [76])

    def test_interventions(self):
        expected = {(0, 0): ((1, 1, 1), (444, 2627)), (0, 1): ((1, 0, 0), (444,)),
                    (1, 0): ((0, 0, 0), ()), (1, 1): ((0, 1, 1), (2627,))}
        for (p, q), (writes, hits) in expected.items():
            r = replay(1, p, q, backend="python")
            self.assertEqual(r.writes, writes)
            self.assertEqual(r.alarms, hits)
            self.assertEqual(r.first_wire, "00" if p else "10")
            self.assertEqual(r.second_wire, "010" if p == q else "000")

    def test_forged_low(self):
        for p, q in product((0, 1), repeat=2):
            self.assertEqual(replay(0, p, q).alarms, ())

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(2)
        with self.assertRaises(ValueError):
            replay(1, 2)


if __name__ == "__main__":
    unittest.main()
