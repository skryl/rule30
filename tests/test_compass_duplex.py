from itertools import product
from unittest import TestCase

from research.compass.duplex import compass_duplex as machine
from research.compass.duplex.compass_duplex import LEFT, MARKER, RIGHT, TICKS, Port
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


class TestCompassDuplex(TestCase):
    def test_walls(self):
        self.assertEqual(len(LEFT), 1962)
        self.assertEqual(len(RIGHT), 155)
        self.assertEqual(machine.columns(18, 0x1ff7f, 0, 40+2*1962)[40+1962:],
                         machine.PREFIX[40:])
        self.assertEqual(RIGHT[:9], "000000110")
        for b, e in product(range(2), repeat=2):
            row = machine.seed(b, e)
            self.assertEqual(cone(row, -7, 4), MARKER)
            _, clock = sample(row, [(t, -39, 40) for t in range(108)])
            for t, wall in enumerate(clock):
                self.assertEqual(wall, "".join(str(c >> (t % 18) & 1)
                                               for c in machine.PREFIX[:40][::-1]))
            _, (rail,) = sample(row, [(TICKS, 9+TICKS, 155)])
            self.assertEqual(rail, RIGHT)

    def test_operations(self):
        for data in product(range(2), repeat=6):
            start = Port(*data)
            row = Row(start.raw(), 3, left="0111011001", right=RIGHT)
            _, (two, four) = sample(row, [(2, 5, 6), (4, 7, 6)])
            self.assertEqual(start.scratch().raw(), two)
            self.assertEqual(start.commit().raw(), four)
            if not start.a:
                continue
            _, words = sample(row, [(TICKS*n, 3+TICKS*n, 6) for n in range(9)])
            old = start
            for n, bits in enumerate(words):
                self.assertEqual(bits, old.raw())
                self.assertEqual(old.value(), (start.value()+n*(2*start.b-1)) % 8)
                old = old.advance()
            self.assertEqual(Port.from_raw(words[1]).d, start.scratch().d)
            self.assertEqual(words[0], words[8])

    def test_one_site_direction(self):
        for e in range(2):
            a, b = (machine.seed(flag, e) for flag in range(2))
            self.assertEqual([i for i in range(-100, 100) if a[i] != b[i]], [7])
            windows = [(TICKS*n, 3+TICKS*n, 6) for n in range(32)]
            for n, (x, y) in enumerate(zip(sample(a, windows)[1], sample(b, windows)[1])):
                u, v = Port.from_raw(x), Port.from_raw(y)
                self.assertEqual((u.b, v.b), (0, 1))
                self.assertEqual((u.e, v.e), (e, e))
                self.assertEqual(u.c, v.c)
                self.assertEqual(u.d ^ v.d, n % 2)
                self.assertEqual((u.value(), v.value()), (-n % 8, n % 8))

    def test_diagnostic(self):
        # Separate counterfactual runs. The installed machine never flips a cell.
        for b, e in product(range(2), repeat=2):
            row = machine.seed(b, e)
            for n in range(4):
                tick = TICKS*n
                windows = [(tick+d, tick+d+3, 6) for d in (2, 4)]
                windows += [(tick+d, tick+d+3, 6) for d in (310, 620, 930)]
                _, normal = sample(row, windows)
                _, changed = sample(row, windows, flip=(tick+2, tick+7))
                self.assertEqual(normal[0], changed[0])
                old = Port.from_raw(normal[0])
                self.assertNotEqual(normal[1][1], changed[1][1])
                self.assertEqual(normal[1][0] != changed[1][0], old.b or old.c)
                for x, y in zip(normal[2:], changed[2:]):
                    self.assertEqual(x[3:], y[3:])
                    self.assertNotEqual(x[2], y[2])

    def test_patch(self):
        self.assertEqual(machine.install(1, 0, -1, "python"), machine.install(1, 0, -1))
        for b, e in product(range(2), repeat=2):
            rows = [machine.install(b, e, z*(2*b-1)) for z in range(-2, 3)]
            self.assertEqual(rows[2], machine.seed(b, e))
            for old, new in zip(rows, rows[1:]):
                left = min(old.start-TICKS, new.start)-len(LEFT)
                stop = new.start+len(new.data)+len(RIGHT)
                _, (actual,) = sample(old, [(TICKS, left, stop-left)])
                self.assertEqual(actual, cone(new, left, stop))

    def test_reader(self):
        indices = {
            (0, 0): (2, 3, 5, 6, 8, 10, 17, 18),
            (0, 1): (2, 3, 5, 6, 8, 11, 12, 14),
            (1, 0): (2, 3, 5, 6, 9, 10, 14, 18),
            (1, 1): (2, 3, 5, 6, 9, 12, 13, 15),
        }
        for (b, e), delays in indices.items():
            reader = machine.calibrate(b, e, 8)
            self.assertEqual(reader.indices, delays)
            for i, (x, y) in enumerate(zip(reader.raw, reader.serial)):
                for width in range(1, 9):
                    self.assertEqual(reader.read(x[:width]), i % (1 << width))
                    self.assertEqual(reader.read(y[:width], serial=True), i % (1 << width))

    def test_all_ticks(self):
        for b, e in product(range(2), repeat=2):
            for y in (-3, 0, 3):
                hits, records = machine.replay(b, e, y, 12, 8)
                delay = TICKS*y*(1-2*b)
                self.assertEqual(hits, [delay] if delay >= 0 else [])
                self.assertEqual(records[-1][1], y+12*(2*b-1))

    def test_errors(self):
        with self.assertRaises(ValueError):
            machine.seed(2, 1)
        with self.assertRaises(ValueError):
            machine.calibrate(1, 0, 0)
        with self.assertRaises(ValueError):
            machine.calibrate(1, 0, 2).read("011")
        with self.assertRaises(ValueError):
            machine.replay(0, 0, 0, -1)
        with self.assertRaises(ValueError):
            Port.from_raw("000000").advance()
