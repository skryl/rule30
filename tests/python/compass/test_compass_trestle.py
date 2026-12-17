"""Exact motion tests and comparison with direct autonomous Rule 30 rows."""
import unittest

from research.compass.trestle import compass_trestle as trestle
from research.forward.local import forward_local
from research.compass_queue.overview.compass_queue import encode, header
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


def position(walker):
    return 3*walker.site+walker.third


class Trestle(unittest.TestCase):
    def replay(self, rules, word, bound):
        p = Program(rules)
        args = (encode(p, word), len(rules), len(header(p)), bound)
        actual, reference = trestle.observe(*args), forward_local.observe(*args)
        trestle.validate(p, word, actual)
        for field in ("events", "bells", "rear_signals", "front_signals", "tail"):
            self.assertEqual(getattr(actual, field), getattr(reference, field))
        return actual

    def test_every_two_letter_input(self):
        for word in words(2):
            run = self.replay(("",), word, 3)
            self.assertEqual([e.value for e in run.events], [*map(int, word), None])

    def test_generated_mark(self):
        run = self.replay(("1", ""), "1", 3)
        self.assertEqual([e.reports(1) for e in run.events], [False, True, False])
        self.assertEqual(run.events[1].seen, 293132)
        self.assertEqual(run.front.h, 13)

    def test_motions(self):
        for a in range(-20, 21):
            for v in range(-3, 4):
                m = trestle.Marker(a)
                old = m.site
                m.move(v)
                self.assertLessEqual(abs(m.site-old), 1)
                self.assertTrue(m.meets(trestle.Marker(a+v)))
                self.assertEqual(m.origin(), a+v == 0)
                self.assertIn(m.third, range(3))

    def test_long_west_approach(self):
        # Synthetic pair streams deliberately cross many early candidates.
        for h in (0, 1, 4, 5, 6, 9, 10, 99, 199, 200, 4000):
            s = trestle.Sensor(5)
            roles = (s.hand, s.spare, s.inwards, s.outwards)
            power = 5
            for _ in range(h):
                self.assertTrue(s.move(2))
            while power <= h:
                power *= 2
            self.assertEqual(position(s.inwards), power)
            self.assertEqual(position(s.spare), 3*h-power)
            for i in range(power):
                self.assertIsNone(s.signal(0))
                self.assertFalse(s.move(0))
            self.assertEqual(s.signal(0), (power//5) % 7)
            self.assertEqual(position(s.spare), 3*h-power)
            self.assertEqual(position(s.inwards), power)
            self.assertTrue(s.outwards.origin())
            self.assertEqual(set(roles), {s.hand, s.spare, s.inwards, s.outwards})

    def test_delayed_window(self):
        # A high on the left is included at the endpoint of the first leg.
        # Further failures double the next flight distance in place.
        s = trestle.Sensor(4)
        for _ in range(3):
            s.move(2)
        for tick in range(33):
            raw = 3 if tick == 0 else int(tick in (4, 6, 13))
            r = s.signal(raw)
            if tick == 32:
                self.assertEqual(r, 1)
                self.assertEqual(position(s.inwards), 32)
                self.assertEqual(position(s.spare), 9-32)
                self.assertEqual(s.h, 3)
            else:
                self.assertIsNone(r)
                self.assertFalse(s.move(raw))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_generated_zero_raw_replay(self):
        p = Program(("0",))
        run = self.replay(p.rules, "1", 3)
        self.assertEqual([e.seen for e in run.events], [8779, 73296, 97873])
        trestle.verify(p, "1", run)


if __name__ == "__main__":
    unittest.main()
