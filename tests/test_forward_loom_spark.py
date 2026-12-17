import unittest

from research.forward_loom.spark.forward_loom_spark import PROGRAM, source, trace


class SparkTests(unittest.TestCase):
    def test_entire_promise_through_32(self):
        for k in range(1, 33):
            for m in range(3*k, 4*k+1):
                z = trace(k, m)
                if m == 4*k:
                    self.assertIsNone(z.period)
                    self.assertEqual(z.commands, 24*k-4*k.bit_count())
                else:
                    self.assertEqual(z.period, 4)
                    orbit = list(PROGRAM.states(z.repeated_state[1], 4, z.repeated_state[0]))
                    self.assertEqual(orbit[0], orbit[4])
                    self.assertTrue(all(w for _, w in orbit))

    def test_examples(self):
        self.assertEqual(trace(1, 4).commands, 20)
        self.assertEqual(trace(1, 3).repeated_state, (2, "0110"))
        for k, m in ((0, 0), (1, 2), (2, 9)):
            with self.assertRaises(ValueError):
                source(k, m)


if __name__ == "__main__":
    unittest.main()
