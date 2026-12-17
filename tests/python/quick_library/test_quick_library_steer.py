import unittest
from itertools import product

from research.general.orbits import orbits
from research.quick_library.steer import quick_library_steer as s
from research.general.rule30.rule30 import Row


class Steer(unittest.TestCase):
    def test_prefixes(self):
        s.validate()

    def test_direct_modes(self):
        for east in (0, 1):
            row = Row(s.bits(s.EAST ^ (2 if not east else 0), 32), 0, s.WEST_TAIL, "00101")
            self.assertEqual(row[1], east)
            t, j = (11, 1) if east else (65, -19)
            word = s.bits(s.EAST, 32) if east else s.bits(s.WEST, 4)
            raw = list(row.cone(j-18, j+len(word)-1, t))[-1]
            self.assertEqual("".join(map(str, raw)), s.strip(-18, 18)+word)

    def test_shared_packet(self):
        for east in (0, 1):
            row = Row(s.bits(s.EAST ^ (2 if not east else 0), 32), 0, s.WEST_TAIL, "110")
            t, j = (462, 42) if east else (325, -95)
            self.assertEqual(t-j, 420)
            marks = [(t*i, j*i-5, 7) for i in range(6)]
            _, answers = orbits.sample(row, marks)
            self.assertEqual(answers, [s.strip(-5, 5)+"0"+str(east)]*6)

    def test_unmixed_inputs(self):
        rows = [s.gate(a, b, 0) for a, b in product((0, 1), repeat=2)]
        x, y, z, u = [int(r.data[::-1], 2) for r in rows]
        self.assertEqual(x ^ y, s.B_MASK)
        self.assertEqual(x ^ z, s.A_MASK)
        self.assertEqual(x ^ u, s.A_MASK | s.B_MASK)
        self.assertEqual(s.A_MASK & s.B_MASK, 0)

    def test_computed_direction(self):
        for n, a, b in product((0, 6), (0, 1), (0, 1)):
            _, hit = s.replay_gate(a, b, n, "01101010111100")
            self.assertEqual(hit, None if a and b else 4+65*(n+1))

    def test_turn_command(self):
        for k in (0, 1, 4):
            stay, turn = s.turnaround(k, False), s.turnaround(k, True)
            self.assertEqual((stay.start, stay.left), (turn.start, turn.left))
            changed = [turn.start+i for i, (a, b) in enumerate(zip(stay.data, turn.data)) if a != b]
            self.assertEqual(max(changed), 464*k+20)
            self.assertGreaterEqual(min(changed), 13*k+19)
            j = 475*k+19
            window = [(11*k, j-200, 380)]
            east, west = [orbits.sample(row, window)[1][0] for row in (stay, turn)]
            self.assertEqual([i for i, (a, b) in enumerate(zip(east, west)) if a != b], [201])

    def test_turn_detector(self):
        for k in (0, 1, 3):
            self.assertEqual(s.replay_turn(k, True)[1], 1636*k+65)
            self.assertIsNone(s.replay_turn(k, False)[1])

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            s.turnaround(-1)
        with self.assertRaises(ValueError):
            s.gate(0, 2)
        with self.assertRaises(ValueError):
            s.gate(0, 1, 0, "x")


if __name__ == "__main__":
    unittest.main()
