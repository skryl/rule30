import os
import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_majority_turn as turn
from research.general.lamp_stop.borrow_script import Op, Sub


def register(n):
    a, b = n & 1, (n >> 1) & 1
    return f"0{a}1{a}{a}0{b}"


def signal(n):
    a, b = n & 1, (n >> 1) & 1
    return (f"{a}1{a}{1-a}0{1-(a ^ b)}1{b}{1-(a & b)}{a | b}{a | (1-b)}")


@unittest.skipUnless(turn.store.EXE.is_file(), "requires the native orbit_fast runner")
class TurnTests(unittest.TestCase):
    def test_independent(self):
        self.assertFalse(turn.LOW & turn.HIGH)
        x = turn.perpetual(0, 0)
        for operand, bit in product(range(4), range(2)):
            y = turn.perpetual(operand, bit)
            self.assertEqual(x.left, y.left)
            changes = {x.start+i for i, z in enumerate(x.data) if z != y.data[i]}
            mask = turn.BASE ^ turn.mask(operand)
            expected = {19-j for j in range(30) if mask >> j & 1}
            self.assertEqual(changes, expected | ({21} if bit else set()))

    def test_motion(self):
        turn.verify_stock()
        for operand, bit in product(range(4), range(2)):
            for flip in (None, "choice", 5, 6):
                z = turn.motion(operand, bit, 19, flip=flip)
                self.assertEqual(z.command, bit)
                n = operand if bit ^ (flip == "choice") else -operand
                changed = 2 if isinstance(flip, int) and (n+flip) % 2 == 0 else 0
                for i, word in zip(z.scheduled, z.data, strict=True):
                    m = n+i
                    if changed and i > flip:
                        m += changed
                    self.assertEqual(word, register(m))
                self.assertEqual(z.site_zero, signal(n+19+changed))

    def test_all_operands(self):
        for operand, k in product(range(4), (0, 1, 2, 17)):
            activation = []
            for bit, flip in product(range(2), (False, True)):
                z = turn.replay(str(bit), operand, k, flip=flip, alarm=False)
                self.assertEqual(z.incoming, bit)
                self.assertEqual(int(z.activation[4]), bit)
                activation.append(z.activation[:4]+z.activation[5:])
                n = operand if bit ^ flip else -operand
                self.assertEqual(z.release, register(n))
                self.assertEqual(z.after, register(n+k))
                self.assertEqual(z.high, (n+k) >> 1 & 1)
                self.assertEqual(z.output, z.high)
            self.assertEqual(len(set(activation)), 1)

    def test_generated(self):
        for bits in ("11", "10"):
            for word in ("000", "010"):
                z = turn.replay(bits, 1, 4, program="AS", word=word, r=4,
                                prior=(Op(6, 1),), final=(Sub("000"),), alarm=False)
                g = int(bits == "11" and "1" not in word)
                self.assertEqual(z.incoming, g)
                self.assertEqual(z.release, register(1 if g else 3))
                self.assertEqual(z.output, 1-g)
        for bit in range(2):
            z = turn.replay(str(bit), 3, 12, weights=(2,), alarm=False)
            self.assertEqual(z.incoming, bit)
            self.assertEqual(z.output, bit)

    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_DOCK"), "requires RULE30_SHIFT_DOCK")
    def test_all_time(self):
        for bits in ("11", "10"):
            for flip in (False, True):
                z = turn.replay(bits, 1, 0, program="AS", flip=flip)
                self.assertEqual(z.output, int(bits == "11") ^ flip)
                self.assertEqual(z.alarm, z.expected if z.output else None)
        for i in range(4):
            z = turn.replay("1", i, 1)
            self.assertEqual(z.output, ((i+1) >> 1) & 1)
            self.assertEqual(z.alarm, z.expected if z.output else None)

    @unittest.skipUnless(os.environ.get("RULE30_TURN_FULL"), "requires RULE30_TURN_FULL")
    def test_late(self):
        for bit in range(2):
            z = turn.motion(3, bit, turn.PERIOD)
            self.assertEqual(z.site_zero, signal((3 if bit else 1)+turn.PERIOD))


if __name__ == "__main__":
    unittest.main()
