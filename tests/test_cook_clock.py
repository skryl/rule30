from unittest import TestCase

from research.compass.ring.compass_ring import PILOT
from research.compass.tally.compass_tally import evolve
from research.general.cook_clock.cook_clock import Example, queue_strip, witness


class CookClock(TestCase):
    def test_exact_pilot_delays(self):
        self.assertEqual(witness("queue", 1), Example("000", "001", 67108864))
        self.assertEqual(witness("ring", 1), Example("000", "001", 13312))

    def test_pilot_language(self):
        for name in ("queue", "ring"):
            for m in range(1, 100):
                example = witness(name, m)
                self.assertEqual(example.delay % m, 0)
                self.assertGreater(example.delay, 0)
                self.assertEqual(len(example.quiet), len(example.marked))
                self.assertLessEqual(len(example.quiet), 3*m)
                for word, answer in ((example.quiet, False), (example.marked, True)):
                    states = PILOT.states(word, len(word))
                    self.assertEqual(any(i == 2 and w.startswith("1") for i, w in states), answer)

    def test_clock_with_odd_factor(self):
        self.assertEqual(witness("queue", 13).marked, "001"*4)
        self.assertEqual(witness("ring", 13).marked, "001")
        self.assertEqual(witness("ring", 7).marked, "001"*7)

    def test_finite_cones(self):
        bits = "00101000100010011101"
        for t in (1, 2, 8, 23, 91):
            direct = evolve(int(bits[::-1], 2), t)
            self.assertEqual(queue_strip(bits, t, "python", 7)[1], f"{direct:020b}"[::-1])

    def test_reject(self):
        for n in (-2, 0):
            with self.assertRaises(ValueError):
                witness("ring", n)
        with self.assertRaises(ValueError):
            witness("other", 1)
