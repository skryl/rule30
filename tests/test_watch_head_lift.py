import unittest
from itertools import product

from research.general.orbits.orbits import EXE, sample
from research.watch_head.lift import watch_head_lift as lift
from research.watch_head.lift.watch_head_lift_check import verify_inverse, verify_pulse


class Lift(unittest.TestCase):
    def test_ambient_periods(self):
        for d, u in product(range(2), repeat=2):
            x = lift.install(d, u)
            self.assertEqual((len(x.left), len(x.data), len(x.right)), (450, 74, 240))
            self.assertEqual(x.start, -57)
            self.assertEqual(x[-14], u)
            for j in range(30):
                for i in range(15):
                    self.assertEqual(x[lift.cut(i)+j], (lift.BELTS[(1-i) % 15] >> j) & 1)
        with self.assertRaises(ValueError):
            lift.install(2, 0)

    def test_first_anywhere(self):
        for d, u in product(range(2), repeat=2):
            x = lift.install(d, u)
            # One full period of each exterior, all joints and all light cones.
            _, rows = sample(x, [(t, -560+t, 900) for t in range(16)])
            first = next((k for k, s in enumerate(rows) if lift.WORD in s), None)
            self.assertEqual(first, 12 if d and u else None)
            if d and u:
                self.assertEqual(rows[12][535:542], lift.WORD)
            else:
                self.assertEqual(rows[0], rows[15])

    def test_reference_station(self):
        x = lift.install(1, 1, 80)
        rows = x.cone(0, 13, 260)
        self.assertEqual(next(t for t, row in enumerate(rows)
                              if lift.WORD in "".join(map(str, row))), 255)
        for d, u in product(range(2), repeat=2):
            _, report = lift.first_alarm(d, u, 0, limit=260)
            self.assertEqual(report, 255 if d and u else None)

    def test_marker_motion(self):
        _, short = lift.replay(10, backend="python")
        _, samples = lift.replay(40)
        self.assertEqual(short, samples[:10])
        self.assertEqual([e.tick for e in short], [118, 142, 165, 191, 212, 236, 259, 288,
                                                   312, 337])
        self.assertEqual([e.offset for e in short], [-1, -1, -2, -2, -1, -1, -2, -1, -1, -2])
        self.assertTrue(all(1 <= a.site-b.site <= 15 for a, b in zip(samples, samples[1:])))
        with self.assertRaises(ValueError):
            lift.replay(0)

    def test_selected_address_diagnostic(self):
        _, visits = lift.replay(12)
        self.assertEqual((visits[3].tick, visits[3].offset), (191, -2))
        self.assertEqual(lift.diagnostic(visits[2]), (189, (-1,)))
        self.assertEqual(lift.diagnostic(visits[6]), (283, (-1,)))
        self.assertEqual(lift.diagnostic(visits[8]), (333, (-1,)))
        self.assertEqual(lift.diagnostic(visits[2], backend="python"), (189, (-1,)))

    def test_repeated_effects(self):
        _, visits = lift.replay(40)
        changed = []
        for e, later in zip(visits, visits[1:]):
            alt = lift.diagnostic(e)
            if alt is not None and alt[0] < later.tick:
                changed.append(e.tick)
        self.assertGreaterEqual(len(changed), 5)
        self.assertLessEqual(max(b-a for a, b in zip(changed, changed[1:])), 313)

    def test_all_inverse_edges(self):
        self.assertEqual(verify_inverse(), 1384)

    def test_all_pulse_edges(self):
        self.assertEqual(verify_pulse(), (4368, 44))

    @unittest.skipUnless(EXE.is_file(), "long native replay")
    def test_long_orbit(self):
        _, v = lift.replay(1024)
        self.assertEqual((v[-1].tick, v[-1].site), (25681, -5156))
        for offset, gap in ((-1, 70), (-2, 125)):
            ticks = [95]+[e.tick for e in v if e.offset == offset]
            self.assertLessEqual(max(b-a for a, b in zip(ticks, ticks[1:])), gap)
        for distance, tick in ((32, 458), (256, 1525), (2048, 10474)):
            self.assertEqual(lift.first_alarm(1, 1, distance)[1], tick)
        self.assertIsNone(lift.first_alarm(0, 1, 2048)[1])


if __name__ == "__main__":
    unittest.main()
