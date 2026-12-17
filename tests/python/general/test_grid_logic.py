"""Independent scalar and packed Rule 30 checks for GridLogicCascade."""

from itertools import product
from random import Random
import unittest

from research.general.grid_logic import grid_logic as gl
from research.general.grid_logic import grid_logic_search as gs
from research.general.grid_product import grid_product as gp
from research.general.grid_wire import grid_wire as g


def flip(word, i):
    return word[:i] + str(1 - int(word[i])) + word[i + 1:]


def responds(row, ticks):
    return row.advance(ticks)[1] ^ row.flip(1).advance(ticks)[1]


class GridLogicTest(unittest.TestCase):
    def test_all_programs(self):
        self.assertEqual({m: gl.check(m) for m in gl.MODES}, {
            "output": 1_048_576,
            "address": 1_048_576,
            "guard": 1_048_576,
            "literal": 2_097_152,
            "twin": 256,
            "three": 4_096,
            "twice": 8_388_608,
        })

    def test_every_local_intervention(self):
        for word in range(512):
            x = g.Cone(-3, 5, word)
            self.assertEqual(responds(x, 1), 1 - x[2])
            self.assertEqual(responds(x, 2), x[2] | x[3])
            y = x.advance(2)
            if responds(x, 2):
                self.assertEqual(y[1], x[1] ^ x[-1] ^ x[0] ^ 1)
            if responds(x, 2) and responds(y, 2):
                group = [x, x.flip(-2), x.flip(-1), x.flip(-1).flip(-2)]
                self.assertGreaterEqual(sum(responds(z, 4) for z in group), 2)

    def test_diagonal_search(self):
        for k in (0, 1, 0x6996, 0x8421, 0x7FFF, 0xFFFF):
            toggles = gl.program("twice", k)
            self.assertEqual(toggles[-1], "1")
            self.assertEqual(gs.evaluate(int(toggles[:-1][::-1], 2)), k)
        # The search works independently of the stored programs.
        for code in (0, 1, 0x145C, 0x16C3, 0x1555555555, (1 << 39) - 1):
            word = f"{code:039b}"[::-1] + "1"
            result = 0
            for s in range(16):
                b = gl.data("twice", s)
                row = g.packet(0, b[:3], b[3] + word)
                x = next(g.run(row, 49, -3, 5)).advance(49)
                if not responds(x, 2) or not responds(x.advance(2), 2):
                    result = None
                    break
                result |= x[1] << s
            self.assertEqual(gs.evaluate(code), result)

    def test_scalar_versus_packed(self):
        rng = Random(49)
        for mode, config in gl.MODES.items():
            for _ in range(8):
                key, s = rng.randrange(config.keys), rng.randrange(config.inputs)
                tail = "".join(rng.choices("01", k=18))
                a = gl.stage(mode, key, s, tail)
                packed = gl.parallel(mode, s, tail, -8, 10)
                self.assertEqual([z >> key & 1 for z in packed], [a[i] for i in range(-8, 11)])
                self.assertEqual(gl.install(mode, key, s, tail)(-5), 1)
                for i, digit in enumerate(gl.program(mode, key)):
                    site = -10 - i
                    expected = int(digit) ^ int(site % 7 == 0)
                    self.assertEqual(gl.install(mode, key, s, tail)(site), expected)

    def test_early_and_address(self):
        for key, s in product((0, 1, 0x6996, 0xFFFF), range(16)):
            f = key >> s & 1
            self.assertEqual(gl.stage("output", key, s, "111")[1], f)
            x = gl.install("address", key, s, "010111")
            y = gl.install("address", key, s, "011111")
            a = next(g.run(x, 33)).advance(33)
            b = next(g.run(y, 33)).advance(33)
            self.assertEqual(a[1], b[1])
            self.assertEqual(gp.branch(a), f)
            self.assertEqual(gp.instruction(a).keep ^ gp.instruction(b).keep, f)

    def test_guard_and_literal(self):
        rng = Random(48)
        for key in (0, 1, 0x6996, 0xCCCC, 0xE817, 0xFFFF):
            direct = 0
            for s in range(16):
                tail = "".join(rng.choices("01", k=20))
                f = key >> s & 1
                x = gl.stage("guard", key, s, tail)
                y = gl.stage("guard", key, s, flip(tail, 0))
                self.assertEqual((x[1], x[2]), (f, 0))
                self.assertEqual(responds(x, 1), 1)
                self.assertNotEqual(x[0], y[0])
                self.assertEqual(x.step()[1], f ^ x[0])
                self.assertNotEqual(x.step()[1], y.step()[1])
                a = gl.stage("literal", key, s, tail)
                self.assertEqual((a[1], a.step()[1]), (f, f ^ int(tail[0])))
                self.assertEqual(responds(a, g.delay(a)), 1)
                direct += responds(a, 1)
            self.assertGreaterEqual(direct, 8)

    def test_binary_two_updates_and_selected_delay(self):
        for key, s, q, r in product(range(16), range(4), range(2), range(2)):
            tail = f"{q}{r}010101"
            x = gl.stage("twin", key, s, tail)
            f = key >> s & 1
            y = x.advance(2)
            self.assertEqual((x[1], x.step()[1], y[1]), (f, f ^ q, f ^ q ^ r))
            self.assertEqual((responds(x, 1), responds(x.step(), 1)), (1, 1))
            self.assertEqual(g.delay(y), 1 + q)
            self.assertEqual(responds(y, g.delay(y)), 1)
            z = gl.stage("twin", key, s, flip(tail, 2 + q)).advance(2)
            self.assertEqual(g.delay(y), g.delay(z))
            self.assertNotEqual(g.operand(y), g.operand(z))
            self.assertNotEqual(y.advance(g.delay(y))[1], z.advance(g.delay(z))[1])

    def test_three_consecutive_readings(self):
        for key, s, q in product((0, 7, 0x35, 0x8C, 0xFF), range(8), range(2)):
            x, y = (gl.stage("three", key, s, f"{q}{r}1011") for r in (0, 1))
            f = key >> s & 1
            self.assertEqual((x[1], x.step()[1]), (f, f ^ q))
            self.assertEqual((responds(x, 1), responds(x.step(), 1)), (1, 1))
            self.assertNotEqual(x.step()[0], y.step()[0])
            self.assertNotEqual(x.advance(2)[1], y.advance(2)[1])

    def test_stationary_two_tick_updates(self):
        for key, s in product((0, 1, 0x6996, 0xCCCC, 0xE817, 0xFFFF), range(16)):
            triples = set()
            for u in (0, 1):
                active = 0
                through = 0
                for q, r in product((0, 1), repeat=2):
                    bits = f"{q}{r}{u}10111"
                    w = gl.install("twice", key, s, bits)
                    self.assertEqual((w(-49), w(-50), w(-51), w(-52)), (0, q, r, u))
                    x = gl.stage("twice", key, s, bits)
                    y, z = x.advance(2), x.advance(4)
                    self.assertEqual(x[1], key >> s & 1)
                    self.assertEqual((responds(x, 2), responds(y, 2)), (1, 1))
                    triples.add((y[1], r, u))
                    active += responds(z, 2)
                    through += responds(x, 4)
                self.assertEqual(active, 3)
                self.assertGreaterEqual(through, 2)
            self.assertEqual(len(triples), 8)

    def test_bad_inputs(self):
        for args in (("twin", 16, 1), ("three", 7, 8), ("twice", 65536, 0)):
            with self.assertRaises(ValueError):
                gl.install(*args)
        with self.assertRaises(ValueError):
            gl.install("output", 1, 0, "11021")


if __name__ == "__main__":
    unittest.main()
