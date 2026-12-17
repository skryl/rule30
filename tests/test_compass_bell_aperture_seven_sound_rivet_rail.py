import unittest

from research.compass_bell_seven_sound.rivet_rail.compass_bell_aperture_seven_sound_rivet_rail import (
    board, first, location, replay,
)


class Rail(unittest.TestCase):
    def check(self, ops, r=0, n=0, tail="0", edit=None):
        initial = board(ops, r, n=n, tail=tail)
        out = replay(initial, len(ops), n, edit=edit)
        registers = []
        instructions = []
        incoming = []
        first_steps = []
        for j, op in enumerate(ops):
            a, b = map(int, op)
            a ^= edit == (j, "a")
            b ^= edit == (j, "b")
            r ^= edit == (j, "r")
            instructions.append(f"{a}{b}")
            registers.append(r)
            r = a ^ (b | r)
            first_steps.append(r)
            r ^= edit == (j, "in")
            incoming.append(1-r)
        r ^= edit == (len(ops), "r")
        registers.append(r)
        self.assertEqual(out.registers, tuple(registers))
        self.assertEqual(out.instructions, tuple(instructions))
        self.assertEqual(out.first_steps, tuple(first_steps))
        self.assertEqual(out.incoming, tuple(incoming))
        f = first(8*len(ops), n)
        self.assertEqual(out.clock.horizontal, f if r else None)
        self.assertEqual(out.clock.vertical, f+19 if r else None)
        self.assertEqual(out.clock.highs, tuple(range(4, f if r else f+20, 13)))

    def test_all_controls(self):
        for op in ("00", "01", "10", "11"):
            for r in (0, 1):
                self.check((op,), r, tail="101111")
        self.check((), 1)

    def test_edits(self):
        ops = ("10", "00", "11", "01", "10")
        for role in ("a", "b", "in", "r"):
            for j in range(len(ops)):
                self.check(ops, 1, tail="0101011", edit=(j, role))
        self.check(ops, 1, edit=(len(ops), "r"))

    def test_parity(self):
        ops = ("10", "00", "10", "10")
        self.check(ops, n=1)
        for j in range(len(ops)):
            self.check(ops, edit=(j, "a"))
        x, y = board(ops, 0), board(ops, 1)
        self.assertEqual(int(x.data[::-1], 2) ^ int(y.data[::-1], 2),
                         1 << (location(len(ops), 0)-x.start))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            board(["001"])
        with self.assertRaises(ValueError):
            board([], 2)
        with self.assertRaises(ValueError):
            replay(board(["10"]), 1, edit=(1, "a"))
