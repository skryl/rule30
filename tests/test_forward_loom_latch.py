import unittest

from research.forward_loom.latch import forward_loom_latch as latch
from research.general.rule30.rule30 import words


class LoomLatch(unittest.TestCase):
    def test_masked_bits(self):
        for gap in (0, 1, 7):
            base = latch.launch("0", 0, gap, "1101000")
            for a in (0, 1):
                for b in (0, 1):
                    other = latch.launch(str(a), b, gap, "1101000")
                    changed = [i for i, (x, y) in enumerate(zip(base.data, other.data))
                               if x != y]
                    r = latch.anchor(4*gap+5)
                    self.assertEqual(changed, [r+6]*a + [r+10+8*gap]*b)
                    answer = latch.replay(str(a), b, gap, "1101000")
                    self.assertEqual(answer.output, int(a and not b))
                    self.assertEqual(answer.last_write, 4*gap+5)

    def test_chain(self):
        answer = latch.replay("1111", gap=1, wake="10"*19)
        self.assertIsNone(answer.first_alarm)
        for i in range(3):
            changed = latch.replay("1111", gap=1, wake="10"*19, flip=i)
            self.assertIsNotNone(changed.first_alarm)
        self.assertEqual(latch.replay("101101", 1, gap=2).output, 1)
        self.assertEqual(latch.replay("101101", 1, gap=2, backend="python").output, 1)

    def test_all_short_inputs(self):
        for tape in words(4):
            step, result = latch.pilot(tape)
            self.assertEqual(result.gates, 2*len(tape)+2)
            self.assertEqual(step is not None, result.first_alarm is not None)

    def test_generated(self):
        for k in range(4):
            tape = latch.blocks("0"*k+"1"+"0"*(3-k))
            step, result = latch.pilot(tape)
            self.assertEqual(step, 12+6*k+2)
            self.assertEqual(result.first_alarm, 19781)
        step, result = latch.pilot(latch.blocks("0000"))
        self.assertIsNone(step)
        self.assertIsNone(result.first_alarm)
        orbit = list(latch.SOURCE.states(latch.blocks("00"), 90))
        for k in range(5):
            self.assertEqual(orbit[6*(2**k-1)], (0, latch.blocks("0"*(2*2**k))))

    def test_bad_data(self):
        for args in (("", 0, 0), ("2", 1, 0), ("1", 2, 0), ("1", 0, -1)):
            with self.assertRaises(ValueError):
                latch.launch(*args)
        with self.assertRaises(ValueError):
            latch.replay("01", flip=1)
