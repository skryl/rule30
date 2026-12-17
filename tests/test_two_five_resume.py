import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.two.five_resume.two_five_resume import Signal, receiver, replay, residue, scale


FAST = INVERSE_EXE.is_file() and EXE.is_file()


class ResumeTest(unittest.TestCase):
    def test_control_and_immediate(self):
        self.assertEqual([scale(i) for i in range(9)], [1, 2, 4, 4, 8, 16, 16, 32, 64])
        for inv in range(2):
            self.assertEqual(replay(0, inv, "10011001101", "python"),
                             Signal(6604, -965, 2, inv, 1, "10011001101"))
            self.assertEqual(len(receiver(inv, "", "python")), 7569)
        with self.assertRaises(ValueError):
            replay(1, 0, "0")
        with self.assertRaises(ValueError):
            receiver(2, "010")

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_residue(self):
        for d in range(4):
            run = residue(2, d)
            self.assertEqual(run, tuple(((d-i) % 4, (d-i+(i == 2)) % 4) for i in range(3)))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_continuation(self):
        for inv in range(2):
            target = str(inv)
            self.assertEqual(replay(0, inv, target), Signal(6604, -965, 2, inv, 1, target))
            self.assertEqual(replay(4, inv, target), Signal(523724, 516155, 2, 1-inv, 1, target))


if __name__ == "__main__":
    unittest.main()
