from itertools import product
import unittest

from research.drum.pitch_logic.drum_pitch_logic import IDENTITY, NAND
from research.drum.pitch_logic_intake_alu.drum_pitch_logic_intake_alu import SWAP, TAILS, compile_update, install, move, replay
from research.general.orbits.orbits import EXE


class AluTests(unittest.TestCase):
    def test_all_compiler_certificates(self):
        self.assertEqual({len(t) for t in TAILS}, {6})
        pairs = {tuple(move(h, move(g, u)) for u in range(4))
                 for g, h in product(range(16), repeat=2)}
        self.assertEqual(len(pairs), 144)
        self.assertNotIn((0, 0, 0, 2), pairs)
        for f in product(range(4), repeat=4):
            g, h, i = compile_update(f)
            self.assertEqual(tuple(move(i, move(h, move(g, u))) for u in range(4)), f)

    def test_program_changes_only_delivery_tail(self):
        _, a, _ = install([NAND], 0)
        _, b, _ = install([SWAP], 0)
        self.assertEqual(len(a), 360+3*324+3)
        changed = {((i-360)//3) % 108 for i, (x, y) in enumerate(zip(a, b)) if x != y}
        self.assertTrue(changed and changed <= set(range(102, 108)))

    def test_ordinary_program_and_phase(self):
        for u in range(4):
            a, c = divmod(u, 2)
            _, state, slots = replay([NAND, SWAP], u)
            self.assertEqual(state, [2*c+a, 2*(1-(a & c))+a, 2*a+1-(a & c)])
            self.assertEqual(len(slots), 12)
            for i, s in enumerate(slots):
                self.assertEqual(s.data, "00000000"+str(s.front))
                self.assertEqual(s.reports, str(s.front & (1-s.rear))+"00000000")
                if i % 2:
                    self.assertEqual(s.front, 0)
                following = slots[i+1].rear if i+1 < len(slots) else state[-1] & 1
                self.assertEqual(following, s.rear ^ s.front)

    def test_lamp_substitution_changes_next_operand(self):
        for u in range(4):
            a, c = divmod(u, 2)
            v = 1-c
            _, states, slots = replay([SWAP, NAND], u, writes={0: v}, right="1001")
            self.assertEqual(int(slots[0].data[8]), c)
            self.assertEqual(states, [2*c+a, 2*a+v, 2*(1-(a & v))+v])
            self.assertEqual([slots[6].front, slots[6].rear], [a, v])

    def test_repeat_write_and_noop(self):
        p = [IDENTITY, SWAP, NAND]
        self.assertEqual(replay(p, 1)[1:], replay(p, 1, writes={0: 1})[1:])
        _, states, _ = replay(p, 1, writes={0: 0, 1: 1})
        self.assertEqual(states, [2, 0, 1, 3])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar(self):
        x = replay([NAND], 3)
        y = replay([NAND], 3, backend="scalar", right="10101")
        self.assertEqual(x[1:], y[1:])

    def test_invalid(self):
        for f in ((0, 1), (0, 1, -1, 2), (0, 1, 2, 4)):
            with self.assertRaises(ValueError):
                compile_update(f)
        for program, u, edits in (([], 0, {}), ([NAND], 4, {}), ([NAND], 0, {1: 0}),
                                  ([SWAP], 1, {0: 2})):
            with self.assertRaises(ValueError):
                replay(program, u, writes=edits)


if __name__ == "__main__":
    unittest.main()
