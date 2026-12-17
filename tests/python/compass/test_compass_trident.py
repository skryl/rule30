"""Physical trajectories and general three-walker transition tests."""
import random
import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import encode, header
from research.compass.trestle import compass_trestle as reference
from research.compass.trident import compass_trident as trident
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class Trident(unittest.TestCase):
    def exercise(self, p, values):
        a, b = reference.Sensor(p), trident.Sensor(p)
        roles = (b.x, b.y, b.z)
        signals = []
        for t, raw in enumerate(values):
            sites = [m.site for m in roles]
            answer = b.signal(raw)
            self.assertEqual(answer, a.signal(raw))
            if answer is not None:
                signals.append((t, answer))
            self.assertEqual(a.move(raw), b.move(raw))
            self.assertEqual(a.h, b.h)
            self.assertEqual(a.shade, b.shade)
            for old, marker in zip(sites, roles):
                self.assertLessEqual(abs(old-marker.site), 1)
                self.assertIn(marker.half, (0, 1))
                self.assertGreaterEqual(marker.site, 0)
        self.assertEqual(set(roles), {b.x, b.y, b.z})
        return signals

    def test_short_synthetic_histories(self):
        for values in product(range(4), repeat=5):
            self.exercise(2, values)

    def test_high_mode(self):
        for h in (5, 6, 9, 10, 11, 39, 40, 999):
            power = 5
            while power <= h:
                power *= 2
            hits = self.exercise(5, [2]*h+[0]*(power+1))
            self.assertEqual(hits, [(power+h, (power//5) % 7)])

    def test_many_missed_windows(self):
        seed = random.Random(991)
        s = [2]*61+[3]+[seed.randrange(4) for _ in range(3200)]+[0]*1200
        self.assertEqual(self.exercise(1, s), [(61+4096, 1)])

    def test_endpoint_choice(self):
        # At tick 7 the left selection rejects a high on its current ray.
        self.assertEqual(self.exercise(4, [2]*3+[3, 0, 0, 0, 1]+[0]*4), [(11, 2)])
        # For a right selection both current bits are outside the window.
        self.assertEqual(self.exercise(4, [2]*3+[0, 0, 0, 0, 3]), [(7, 1)])

    def replay(self, rules, word, count):
        p = Program(rules)
        args = (encode(p, word), len(rules), len(header(p)), count)
        actual, oracle = trident.observe(*args), reference.observe(*args)
        trident.validate(p, word, actual)
        for field in ("tail", "events", "bells", "rear_signals", "front_signals"):
            self.assertEqual(getattr(actual, field), getattr(oracle, field))
        return actual

    def test_ordinary(self):
        for w in words(2):
            t = self.replay(("",), w, 3)
            self.assertEqual([e.value for e in t.events], [*map(int, w), None])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the independent replay")
    def test_generated_symbol(self):
        p = Program(("1", ""))
        run = self.replay(p.rules, "1", 3)
        self.assertEqual([e.reports(1) for e in run.events], [False, True, False])
        self.assertEqual(run.events[1].seen, 293132)
        trident.verify(p, "1", run)


if __name__ == "__main__":
    unittest.main()
