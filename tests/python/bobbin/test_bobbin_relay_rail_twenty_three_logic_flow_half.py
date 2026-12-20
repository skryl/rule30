import unittest
from collections import deque

from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_flow_half as half


class HalfTest(unittest.TestCase):
    def test_literal_rotation(self):
        for width in (2, 3):
            for i in range(2*width):
                first = half.entrance(i)
                low, high = (half.seed(i, b, width) for b in (0, 1))
                self.assertEqual(low.start, high.start)
                delta = [j+low.start for j, (a, b) in enumerate(zip(low.data, high.data))
                         if a != b]
                self.assertEqual(delta, [-len(first)-half.PIN])
                for b, row in enumerate((low, high)):
                    raw = first + half.rotate_body(width, b)
                    self.assertEqual(row.data[::-1], half._advance(raw, 1))
                    _, stages, zero = half.read(row, i, width)
                    add = (i % 2) ^ b
                    self.assertEqual(stages[0], (i//2, i % 2))
                    for step in range(1, width+1):
                        self.assertEqual(stages[step], (i//2+step*add,
                                                        add if step < width else 0))
                    self.assertEqual(zero, int(stages[-1][0] == 0))

    def test_generator_panels(self):
        for cmd, expected in zip(half.COMMANDS, half.TRANSITIONS, strict=True):
            for i, state in enumerate(expected):
                row = half.generator_seed(i, cmd)
                _, out, zero = half.read_generator(row, i)
                self.assertEqual(out, (int(state), 0))
                self.assertEqual(zero, int(state == "0"))

    def test_all_46656_functions(self):
        # Cross-check the finite algebra separately from the physical replays.
        closed = {"012345"}
        pending = deque(closed)
        maps = [str.maketrans("012345", action) for action in half.TRANSITIONS]
        while pending:
            state = pending.popleft()
            for action in maps:
                out = state.translate(action)
                if out not in closed:
                    closed.add(out)
                    pending.append(out)
        self.assertEqual(len(closed), 6**6)

    def test_domain(self):
        for i, bit, width in ((4, 0, 2), (6, 0, 3), (5, 2, 3), (0, 0, 1)):
            with self.assertRaises(ValueError):
                half.seed(i, bit, width)


if __name__ == "__main__":
    unittest.main()
