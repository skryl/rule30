from itertools import product
from unittest import TestCase

from research.compass.switch import compass_switch as walk
from research.compass.switch.compass_switch import MARKER, MIDDLE, PROGRAM, TICKS, Port, State
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


class TestCompassSwitch(TestCase):
    def test_clock(self):
        self.assertEqual(walk.rewind(2263+155)[2263:], walk.LEFT)
        for u in range(2):
            seed = walk.seed(u)
            self.assertEqual(cone(seed, -17, 1), MARKER)
            _, cells = sample(seed, [(t, 0, 2) for t in range(400)])
            low = [t for t, pair in enumerate(cells) if pair[0] == "0"]
            self.assertEqual(low, [9, *range(17, 138, 10), *range(145, 400, 10)])
            self.assertTrue(all(cells[t][1] == "0" for t in low))

    def test_arbitrary_port(self):
        for data in product(range(2), repeat=4):
            old = Port(*data)
            row = Row(old.raw()+PROGRAM, 4, left="0111011001")
            for d in (0, 50):
                _, words = sample(row, [(TICKS*n+d, TICKS*n+d+4, 25) for n in range(9)])
                port = old
                for word in words:
                    expected = port.prepare().raw()+MIDDLE if d else port.raw()+PROGRAM
                    self.assertEqual(word, expected)
                    new = port.prepare().apply()
                    self.assertEqual(new.c+2*new.d, (port.c+2*port.d+2*port.b-1) % 4)
                    port = new
                self.assertEqual(words[0], words[8])

    def test_diagnostics(self):
        # The changed runs here are interventions solely for causal comparison.
        for data in product(range(2), repeat=4):
            row = Row(Port(*data).raw()+PROGRAM, 4)
            windows = [(t, t+4, 4) for t in (50, 64, 128)]
            _, usual = sample(row, windows)
            _, changed = sample(row, windows, flip=(0, 7))
            self.assertNotEqual(usual[0][2], changed[0][2])
            self.assertEqual(usual[0][1], changed[0][1])
            self.assertNotEqual(usual[1][1], changed[1][1])
            _, modified = sample(row, windows, flip=(50, 56))
            self.assertNotEqual(usual[1][1], modified[1][1])
            self.assertEqual(usual[1][::3], modified[1][::3])
            self.assertNotEqual(usual[2][0], modified[2][0])

    def test_orientation(self):
        a, b = walk.seed(0), walk.seed(1)
        self.assertEqual([j for j in range(-2500, 100) if a[j] != b[j]], [5])
        for u in range(2):
            s = State(1, 1-u, 0)
            self.assertEqual(walk.install(s), walk.seed(u))
            for n in range(48):
                self.assertEqual(s.rank(), n)
                self.assertEqual(s.port().trend(), u)
                if not n % 4:
                    self.assertEqual(s.y, (2*u-1)*(n//2))
                s = s.advance()

    def test_patch(self):
        s = State(1, 0, -2)
        self.assertEqual(walk.install(s, "python"), walk.install(s))
        for h, b, y in product(range(2), range(2), range(-2, 3)):
            s = State(h, b, y)
            old, new = walk.install(s), walk.install(s.advance())
            start = min(old.start-TICKS, new.start)-len(walk.LEFT)
            stop = new.start+len(new.data)+10
            _, (actual,) = sample(old, [(TICKS, start, stop-start)])
            self.assertEqual(actual, cone(new, start, stop))

    def test_reader(self):
        delays = [(0, 1, 3, 5, 7, 9, 11, 13, 16),
                  (0, 1, 3, 7, 8, 11, 12, 14, 18)]
        for u in range(2):
            reader = walk.calibrate(u, 9)
            self.assertEqual(reader.indices, delays[u])
            for i, (x, y) in enumerate(zip(reader.raw, reader.serial)):
                for w in range(1, 10):
                    self.assertEqual(reader.read(x[:w]), i % (1 << w))
                    self.assertEqual(reader.read(y[:w], serial=True), i % (1 << w))

    def test_all_ticks(self):
        for h, b, y in product(range(2), range(2), (-3, 0, 3)):
            s = State(h, b, y)
            hits, records = walk.replay(s, 12, 8)
            self.assertEqual(hits, [TICKS*(k-s.rank()) for k in (0, 2)
                                    if 0 <= k-s.rank() <= 12])
            self.assertEqual(records[-1][1], State(h, b, y+6*(2*s.port().trend()-1)))
            directions = [r[1].b for r in records]
            for i in range(9):
                self.assertEqual(len(set(directions[i:i+4])), 2)

    def test_errors(self):
        with self.assertRaises(ValueError):
            walk.seed(2)
        with self.assertRaises(ValueError):
            State(0, 2, 1)
        with self.assertRaises(ValueError):
            walk.calibrate(0, 0)
        with self.assertRaises(ValueError):
            walk.replay(State(0, 0, 0), -1)
