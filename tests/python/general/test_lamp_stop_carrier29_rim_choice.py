from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_choice as receiver
from research.general.orbits.orbits import EXE


class RimChoice(TestCase):
    def test_guard(self):
        for t in range(27000):
            m = receiver.distance(t)
            guard = 3*((t+84)//85)
            self.assertTrue(guard < m <= guard+140)
            self.assertEqual((t+3888+293*m) % 140, 70)
            self.assertEqual(receiver.deadline(t, 1), receiver.deadline(t)+8497)

    def test_patch(self):
        x, y = (receiver.board(bits) for bits in ("0", "1"))
        self.assertEqual(x.row.left, y.row.left)
        self.assertEqual(x.row.start, 2)
        self.assertEqual(x.row.data[:-750], y.row.data[:-750])
        self.assertEqual(x.end, y.end)
        with self.assertRaises(ValueError):
            receiver.observe("1", edit=True)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_program(self):
        for bit in ("0", "1"):
            answer = receiver.observe(bit)
            self.assertEqual(answer.event, (74420, 0, int(bit)))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_conditional_bank(self):
        banks = receiver.Banks("0", "1")
        zero, one, changed = (receiver.observe(b, banks=banks, edit=e)
                              for b, e in (("0", False), ("1", False), ("1", True)))
        self.assertEqual([z.decision for z in (zero, one, changed)], [0, 1, 1])
        self.assertEqual(zero.event, (277469, 0, 1))
        self.assertEqual(one.event, (277469, 0, 0))
        self.assertEqual(changed.event, zero.event)


if __name__ == "__main__":
    main()
