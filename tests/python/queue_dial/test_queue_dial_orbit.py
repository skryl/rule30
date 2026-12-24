import unittest

from research.general.rule30.rule30 import Program, words
from research.queue_dial.orbit.queue_dial_orbit import (
    Burst, Echo, Scout, Stream, Visit, replay, seed,
)


class Orbit(unittest.TestCase):
    def test_shift(self):
        self.assertEqual(seed("").start, 0)
        self.assertEqual(seed("01").start, -52)
        self.assertEqual(len({seed(w) for w in words(5)}), 63)
        self.assertEqual({seed(w).data for w in words(5)}, {"1"})

    def test_every_packet(self):
        for pole in (0, -4, -6, -52):
            stream = Stream()
            scout = Scout(pole)
            bits = 1
            for tick in range(1600):
                stream.advance(bits)
                raw = pole+tick >= 0 and bits >> (pole+tick) & 1
                received = scout.advance(raw, stream, tick)
                if tick < -7*pole or (tick+pole) % 6:
                    self.assertIsNone(received)
                else:
                    age = (tick+pole)//6
                    expected = (False, False)
                    if age:
                        k = (age & -age).bit_length()-1
                        expected = (k % 3 == 0, age == 1 << k)
                    self.assertEqual(received, expected)
                bits ^= (bits << 1) | (bits << 2)

    def test_mirror_at_zero_and_positive_delays(self):
        for delay in range(32):
            pulse = Echo()
            for _ in range(6*delay):
                pulse.advance()
            pulse.chase()
            for _ in range(6*delay):
                self.assertNotEqual(pulse.returning, 0)
                pulse.advance()
            self.assertEqual(pulse.returning, 0)
            self.assertEqual(pulse.mark.position, 3*delay)

    def test_reacquire_rear_at_every_phase(self):
        # Include the exact record and the release of an empty tail.
        for r in (1, 2, 4, 8, 16, 32):
            for s in [*range(r//2+1, r+1), 2*r]:
                for b in "01":
                    pulse = Burst(b, (s != 2*r, s in (r, 2*r)))
                    finish = s+(6 if b == "1" else 4)*r
                    for u in range(s+1, finish+1):
                        for _ in range(6):
                            pulse.ordinary()
                        done = pulse.receive((False, u & (u-1) == 0))
                        self.assertEqual(done, u == finish, (s, b, u))

    def test_short_words(self):
        for w in words(2):
            _, _, visits, _ = replay(Program(("",)), w, 900, stride=31)
            self.assertEqual([v.answer for v in visits], [*w, "halt"])

    def test_generated_low_full_history(self):
        _, first, visits, total = replay(Program(("0",)), "1", 800)
        self.assertEqual(first, 42)
        self.assertEqual(visits, [Visit(54, "1"), Visit(294, "0"), Visit(774, "halt")])
        self.assertEqual(total, 775)

    def test_both_live_echo_orders(self):
        for rule, a, b in (("01", 2598, 3078), ("10", 1926, 2310), ("11", 2694, 3078)):
            _, _, visits, _ = replay(Program((rule, "", "")), "1", 6200, stride=61)
            self.assertEqual(visits, [Visit(54, "1"), Visit(a, rule[0]),
                                      Visit(b, rule[1]), Visit(6150, "halt")])

    def test_stop_before_setup(self):
        _, first, visits, _ = replay(Program(("1",)), "10", 40)
        self.assertIsNone(first)
        self.assertEqual(visits, [])
