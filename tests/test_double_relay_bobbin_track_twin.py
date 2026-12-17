import unittest

from research.double_relay_bobbin_track.symbolic import double_relay_bobbin_track_symbolic as dag
from research.double_relay_bobbin_track.twin.double_relay_bobbin_track_twin import EXAMPLE, Layout, State, initial, read, replay, rows


class TwinTests(unittest.TestCase):
    def test_bank_geometry(self):
        layout = Layout(rows(EXAMPLE))
        self.assertEqual((layout.B, layout.N, layout.lengths[5]), (256, 50868224, 406945796))
        start = State(0, 2, 0)
        word = initial(layout, start)
        self.assertEqual(8*word.bits, 4883812352)
        self.assertEqual(dag.read(layout, word), (0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1))
        self.assertEqual(read(layout, word).state(), start)
        with self.assertRaisesRegex(ValueError, "multiple separators"):
            read(layout, dag.initial(layout, (0, 1, 3, 3, 0, 1)))

    def test_prefix_and_restore(self):
        layout = Layout(rows(EXAMPLE))
        word = initial(layout, State(0, 0, 1))
        pending = dag.advance(layout, word).word
        self.assertEqual(dag.read(layout, pending), (4, 5, 5, 8, 6, 5, 5))
        split = read(layout, pending)
        self.assertEqual((split.left, split.right), ((1, 2, 0), (0, 2, 1)))
        with self.assertRaisesRegex(ValueError, "pending"):
            split.state()
        released = dag.advance(layout, pending).word
        self.assertEqual(dag.read(layout, released), (18, 19, 19, 21, 18, 20, 19, 19))
        self.assertEqual(read(layout, released).state(), State(2, 0, 1))

    def test_instructions(self):
        for op in ("incX", "incY", "decX", "decY", "halt"):
            args = {"i": (1,), "d": (1, 2), "h": ()}[op[0]]
            table = ((op, *args), ("halt",), ("halt",))
            for x in range(4):
                for y in range(4):
                    state = State(0, x, y)
                    steps = list(replay(table, state, 3))
                    self.assertEqual(steps[0][2].state(), state)
                    self.assertIsNone(steps[-1][2])
                    self.assertEqual(steps[-1][1].word.bits, 0)
                    if op != "halt":
                        self.assertEqual(steps[-2][2].state(), state.step(table))
                    if op.startswith("dec"):
                        self.assertEqual(steps[1][2].marker, 7+((x if op == "decX" else y) == 0))
                    self.assertEqual(len(steps), {"i": 3, "d": 4, "h": 2}[op[0]])

    def test_transfer(self):
        steps = list(replay(EXAMPLE, State(0, 2, 0), 20))
        self.assertEqual([t for t, _, s in steps if s and s.marker == 3], [0, 2, 3, 5, 6, 8, 10])
        self.assertEqual(steps[-2][2].state(), State(3, 0, 1))
        t, final, snapshot = steps[-1]
        self.assertIsNone(snapshot)
        self.assertEqual((t, final.sweeps), (11, 286))
        self.assertEqual(final.commands, 757780262257435738703032773005091388191061931539563285768)

    def test_shared_exponential_banks(self):
        state = State(0, 100, 80)
        steps = list(replay(EXAMPLE, state, 9))
        self.assertEqual(steps[0][2].left, (2**100, 2**80, 0))
        self.assertEqual(steps[0][1].word.bits, 128979373116156689101895908043076436480)
        self.assertEqual(steps[-1][2].state(), State(0, 97, 83))
        self.assertEqual(steps[-1][1].sweeps, 99)
