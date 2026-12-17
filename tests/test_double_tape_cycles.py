import unittest

from research.compass.overview import compass
from research.double_tape.cycles import double_tape_cycles as cycles
from research.general.orbits.orbits import sample


class Cycles(unittest.TestCase):
    def test_marker_and_first_taps(self):
        rays = cycles.trigger(0, 4)
        self.assertEqual(rays, (196, 193, 192, 189))
        for k, j in enumerate(rays):
            t = 2020 << k
            raw = sample(cycles.marker(0), [(t, t+j, 200-j+1)], "python")[1][0]
            self.assertEqual(raw[0], str(1-compass.stock(j)))
            self.assertEqual(raw[1:], "".join(str(cycles.marker(0)[i]) for i in range(j+1, 201)))

    def test_real_later_countdown(self):
        b, horizon = 0, 4
        control = cycles.marker(3*(b+horizon)+1)
        rays = cycles.trigger(0, 3)
        windows = [(0, 200, 1), (1, 199, 1)]
        windows.extend((2020 << k, j+(2020 << k), 1) for k, j in enumerate(rays))
        unchanged = sample(control, windows, "python")[1]
        changed = sample(control, windows, "python", flip=(0, 200))[1]
        self.assertEqual(unchanged[:2], ["1", "1"])
        self.assertEqual(changed[:2], ["1", "0"])
        for i, r in enumerate(rays):
            self.assertEqual(unchanged[i+2], str(compass.stock(r)))
            self.assertNotEqual(unchanged[i+2], changed[i+2])

    def test_delayed_detector(self):
        x = cycles.marker(2)
        windows = []
        for t in (0, 2020, 4040):
            windows.extend([(t, t+200, 1), (t+1, t+199, 1)])
        self.assertEqual(sample(x, windows, "python")[1], ["1", "1", "1", "1", "0", "0"])

    def test_controlled(self):
        for i in range(3):
            for phase in (0, 1871):
                out = cycles.controlled(i, phase)
                self.assertEqual(len({p ^ q ^ s for p, q, s in out}), 1)
                self.assertEqual({(p, q) for p, q, _ in out}, {(0, 0), (0, 1), (1, 0), (1, 1)})

    def test_future_difference(self):
        move = cycles.downstream(0, 3)
        self.assertEqual((move.source, move.target), (196, 189))
        self.assertEqual(move.changed, (196,))
        self.assertEqual((move.phase_shift, move.first_delay, move.repeat_delay), (9, 18, 8))
        self.assertEqual(move.observations, ((1, 0), (0, 1), (1, 0)))
        other = cycles.downstream(1, 2, phase=1871)
        self.assertEqual(other.changed, (190, 193))
        self.assertTrue(all(x != y for x, y in other.observations))


if __name__ == "__main__":
    unittest.main()
