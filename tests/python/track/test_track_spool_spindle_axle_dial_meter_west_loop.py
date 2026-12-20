"""Conditional arithmetic, generated steering cells and cyclic controllers."""

from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_west_loop as loop
from research.track.spool import spindle_axle_dial_meter_west_loom as loom

CODE = tuple(map(loop.parse, ("3:6:1", "4:8:7", "3:2:5", "2:1:1:1")))


def arithmetic(test, code, result, initial, t=0, flip=None):
    flags, values = [initial], []
    for i, a in enumerate(code):
        add = a.invert ^ flags[-1] ^ int(i == flip)
        values.append((a.first + a.second + add) % (1 << a.width))
        flags.append(int(bool(values[-1])))
        t += 9 + 6*a.width
    test.assertEqual(result.flags, tuple(flags))
    test.assertEqual(result.values, tuple(values))
    test.assertEqual(result.resets, (0,)*len(code))
    test.assertEqual(result.terminal, (t, 6*len(code)+8-t))


class Compiler(TestCase):
    def test_syntax(self):
        for bad in ("0:0:0", "1:2:0", "2:0:-1", "2:0:0:2", "1:1", "abc"):
            with self.assertRaises(ValueError):
                loop.parse(bad)
        self.assertEqual(loop.parse("4:12:9"), loop.Instruction(4, 12, 9, 0))
        self.assertEqual(len(loop.wire(CODE)), 108)
        self.assertEqual(loom.crop(CODE, 1, 0).row.data[:-1],
                         loom.crop(CODE, 1, 1).row.data[:-1])
        with self.assertRaises(ValueError):
            loom.install([])
        with self.assertRaises(ValueError):
            loom.install(CODE, bound=2)

    def test_exact_pulse_prefix(self):
        code = CODE[:2]
        stream = next(loom.states(code))
        self.assertEqual(stream, bytes(map(int, loop.wire(code*3)[:len(stream)])))
        self.assertEqual(stream, bytes(map(int, loop.wire(code*2 + CODE[2:])[:len(stream)])))

    def test_wallpaper(self):
        for b in (0, 1):
            x = loom.install([loop.Instruction(1, 0, 0, b)])
            period = x.row.left
            self.assertEqual(period[:2661], period[2661:])
            for n in (0, 1, 2, 6, 15, 29):
                y, margin = loom._before(period, 6, 15, n)
                self.assertEqual(margin, 43)
                for _ in range(n):
                    z = y+y[:2]
                    y = "".join(str(int(z[i+2]) ^ (int(z[i+1]) | int(z[i])))
                                for i in range(len(y)))
                self.assertEqual(y, period)

    def test_small_periods(self):
        for invert, prefix in enumerate((996, 3344)):
            code = [loop.Instruction(1, 0, 0, invert)]
            x, y = (loom.install(code, flag) for flag in (0, 1))
            self.assertEqual((1-x.row.start, len(x.row.left)), (prefix, 5322))
            self.assertEqual(x.row.left, y.row.left)
            self.assertEqual(x.row.data[:-1], y.row.data[:-1])
            self.assertEqual((x.row[8], y.row[8]), (0, 1))


@skipUnless(EXE.is_file(), "build orbit_fast")
class Physical(TestCase):
    def test_truth_table(self):
        for a, b, inv in product(range(4), range(4), range(2)):
            code = [loop.Instruction(2, a, b, inv)]
            x = loop.compact(code)
            for flip in (None, 0):
                arithmetic(self, code, loop.observe(x, flip=flip), 0, flip=flip)

    def test_branch(self):
        code = CODE+(loop.Instruction(49, 1 << 48, (1 << 48)-1, 1),)
        x = loop.compact(code)
        before = loop.observe(x)
        arithmetic(self, code, before, 0)
        for flip in range(len(code)):
            after = loop.observe(x, flip=flip)
            arithmetic(self, code, after, 0, flip=flip)
            self.assertEqual(before.values[:flip], after.values[:flip])
            self.assertEqual((before.values[flip] ^ after.values[flip]) & 1, 1)

    def test_loom(self):
        # More than one actual period of the western exterior enters the cone.
        for invert in (0, 1):
            code = [loop.Instruction(1, 0, 0, invert)]
            x = loom.install(code, flag=1)
            for flip in (None, 413):
                z = loom.observe(x, 600, flip=flip)
                arithmetic(self, code*600, z, 1, flip=flip)
                y = loom.crop(code, 600, flag=1)
                self.assertEqual(z, loom.observe(y, 600, flip=flip))
                with self.assertRaises(ValueError):
                    loom.observe(y, 601)

    def test_wide_loom(self):
        code = CODE+(loop.Instruction(11, 2018, 29, 1),)
        x = loom.crop(code, 20, flag=1)
        for flip in (None, 57):
            arithmetic(self, code*20, loom.observe(x, 20, flip=flip), 1, flip=flip)

    @skipUnless(PIN.is_file(), "build hidden_tile_pin")
    def test_source(self):
        for bit in (0, 1):
            x = loop.linked(f"00{bit}00", "1", CODE, crop=True)
            self.assertEqual((x.source, x.time), ((55, -25382), 53484))
            for flip in (None, "source", 2):
                z = loop.observe(x, flip=flip)
                self.assertEqual(z.source, bit)
                arithmetic(self, CODE, z, (1-bit) ^ int(flip == "source"),
                           t=x.time, flip=flip)

    @skipUnless(PIN.is_file(), "build hidden_tile_pin")
    def test_source_loom(self):
        code = [loop.Instruction(1, 0, 0, 1)]
        x = loom.linked("00000", "1", code)
        y = loom.linked("00100", "1", code, clip=12)
        self.assertEqual((x.source, x.time), ((55, -25382), 53484))
        self.assertEqual((x.row.start, len(x.row.left)), (1-3344-43*53484, 5322))
        a, b = loom.observe(x, 12), loom.observe(y, 12)
        self.assertEqual((a.source, b.source), (0, 1))
        arithmetic(self, code*12, a, 1, t=x.time)
        arithmetic(self, code*12, b, 0, t=x.time)
        c = loom.observe(y, 12, flip="source")
        self.assertEqual((c.flags, c.values), (a.flags, a.values))

    @skipUnless(PIN.is_file(), "build hidden_tile_pin")
    def test_complete_row(self):
        x = loop.linked("00100", "1", CODE)
        y = loop.linked("00100", "1", CODE, crop=True)
        self.assertTrue(x.row.data.endswith(y.row.data))
        self.assertEqual(loop.observe(x), loop.observe(y))


if __name__ == "__main__":
    main()
