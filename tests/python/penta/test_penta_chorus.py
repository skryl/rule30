import unittest

from research.compass.tally.compass_tally import Board
from research.flare.first.flare_first import bit
from research.general.orbits.orbits import sample
from research.penta.chorus.penta_chorus import contact, deadline, mount, opening, run, step


class Chorus(unittest.TestCase):
    def test_all_heartbeat_samples(self):
        horizon = 27
        end = deadline(horizon)
        windows = [(t, 2, 1) for t in range(end+1)]
        clock = [str(bit(40+39*t)) for t in range(end)]
        self.assertEqual(clock[-1], "0")
        for tick in (1, 27):
            for z in (0b101011011111, 0b101011011110):
                x = mount(z, horizon, tick)
                y = z
                for _ in range(tick):
                    y = step(y)
                _, cells = sample(x, windows)
                self.assertEqual(cells[:-1], clock)
                self.assertEqual(cells[-1], str(1-(y & 1)))
                a = contact(horizon, tick)
                _, changed = sample(x, windows, flip=(tick, a))
                self.assertEqual(changed[:-1], clock)
                self.assertEqual(changed[-1], str(y & 1))

    def test_first_pair(self):
        for backend in ("auto", "python"):
            for z in (0, 1):
                check = run(z, 1, 1, backend)
                self.assertEqual(check.through, 600)
                self.assertEqual(check.report, 600 if z else None)
                self.assertEqual(check.flipped, None if z else 600)

    def test_tapes(self):
        for raw in ("", "0", "1"):
            q = Board(0, "0"+raw+"0")
            for empty in (True, False):
                z, t = opening(raw, empty)
                self.assertEqual(t, 3329 if not raw or (raw == "1" and not empty) else 13313)
                self.assertEqual(t % 26, 1)
                for _ in range(t):
                    z = step(z)
                self.assertEqual(z & 1, not raw if empty else raw == "1")
                if not empty:
                    self.assertEqual(((t-1)//q.P) % 8, {"": 4, "0": 0, "1": 2}[raw])
                self.assertEqual(opening(raw, empty, 13)[1], t+q.P*8*13)

    def test_invalid(self):
        for h, t in [(0, 1), (100, 26), (101, -25), (1, 0)]:
            with self.assertRaises(ValueError):
                contact(h, t)
        for raw, k in [("2", 0), ("10", 0), ("", -1)]:
            with self.assertRaises(ValueError):
                opening(raw, retry=k)


if __name__ == "__main__":
    unittest.main()
