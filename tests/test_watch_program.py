import random
import unittest

from research.watch.program import watch_program as prog
from research.general.watched.watched import marked, rewrite


def literal(bits, width):
    row = (prog.WALL * (width // 155 + 1))[:width]
    for bit in reversed(bits):
        data = bytearray()
        a, b = bit, 0
        for x in row:
            data.append(a)
            a, b = x ^ (a or b), a
        row = data
    return bytes(row)


class Programs(unittest.TestCase):
    def test_patch_and_fixed_period(self):
        rng = random.Random(123)
        self.assertEqual(len(prog.WALL), 155)
        for _ in range(20):
            control = [rng.randrange(7) for _ in range(8)]
            if sum(control) % 2:
                control.append(0)
            left = prog.patch(control)
            self.assertEqual(literal(prog.plan(control), len(left) + 465),
                             left + prog.WALL * 3)

    def test_full_cone(self):
        rng = random.Random(77)
        for _ in range(100):
            control = [rng.randrange(9) for _ in range(6)]
            if sum(control) % 2:
                control.append(0)
            prog.replay(control, rng.randrange(2**100), 120)

    def test_delayed_gates(self):
        for n in (0, 1, 7, 32):
            passes = 13 + 2 * n
            for g in range(16):
                for bits in range(4):
                    a, b = bits & 1, bits >> 1
                    w = prog.gate(g, a, b) | (0xABCDEF << 64)
                    self.assertEqual((w >> 15) & 3, bits)
                    for z in (0, 1):
                        count = passes + z
                        commands = prog.program(count)
                        self.assertEqual(len(prog.patch(commands)) % 155, 0)
                        r = prog.replay(commands, w, 4 * count + 150)
                        if (g >> bits) & 1 ^ z:
                            self.assertEqual(r.first, 4 * count + 1)
                        else:
                            self.assertIsNone(r.first)
                            self.assertIsNotNone(r.stable)

    def test_early(self):
        for w in (4, 8, 12, 0x71A09, 0x88AA2):
            x = w
            m = 1
            while not marked(x):
                x = rewrite(x)[0]
                m += 1
            self.assertEqual(prog.replay(prog.program(100), w).first, 4 * m)

    def test_permanent(self):
        for count in (0, 1, 2, 3, 12, 100):
            for aligned in (False, True):
                commands = prog.program(count, aligned)
                r = prog.replay(commands, 0xFEED52, 4 * count + 160)
                if count % 2:
                    self.assertEqual(r.first, 4 * count + 1)
                else:
                    self.assertIsNone(r.first)
                    self.assertIsNotNone(r.stable)

    def test_count_selects_opcode(self):
        for g in range(16):
            for b in (0, 1):
                rows = []
                for a in (0, 1):
                    control, w = prog.select(g, a, b)
                    self.assertEqual(control, (3,) * prog.COUNTS[g])
                    self.assertEqual(w, 0x220AB6 | (a << 13) | (b << 52))
                    r = prog.replay(control, w | (0x555 << 1024), 720)
                    if (g >> (a + 2 * b)) & 1:
                        self.assertIsNotNone(r.first)
                    else:
                        self.assertIsNone(r.first)
                        self.assertIsNotNone(r.stable)
                    row = list(prog.cone(control, w, 20))[-1]
                    self.assertEqual(row >> 35 & 1, a ^ b)
                    rows.append(row)
                self.assertEqual(rows[0] ^ rows[1], 1 << 35)

    def test_switch_between_loops(self):
        for b in (0, 1):
            for a in (0, 1):
                commands, w = prog.select(5, a, b)
                self.assertEqual(len(commands), 25)
                r = prog.replay(commands, w, 450)
                self.assertEqual(r.first, None if a else (406 if b else 350))
                self.assertEqual(r.stable, (320 if b else 230) if a else None)
                before = list(prog.cone(commands, w, 100))[-1]
                self.assertEqual(before >> 15 & 1, int(a == b))
                self.assertIsNotNone(prog.replay(prog.hold(24), w).stable)

    def test_invalid(self):
        for call, args in [(prog.hold, (-1,)), (prog.patch, ([0],)),
                           (prog.patch, ([-1],)), (prog.gate, (16, 1, 1)),
                           (prog.replay, ([], -1))]:
            with self.assertRaises(ValueError):
                call(*args)


if __name__ == "__main__":
    unittest.main()
