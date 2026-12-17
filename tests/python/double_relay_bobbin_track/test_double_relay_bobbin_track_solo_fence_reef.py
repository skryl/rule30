from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.solo_fence_reef.double_relay_bobbin_track_solo_fence_reef import (
    EMIT, STATES, STOCK, mux, program, replay, stream,
)
from research.general.orbits.orbits import sample


class ReefTests(TestCase):
    def test_table(self):
        # Edit the first generated token to choose all three starting states.
        self.assertEqual(set(EMIT), {"".join(p) for p in product("012", repeat=3)})
        for f in EMIT:
            board = program([f], "111")
            for s in range(3):
                trace = replay(board, edit=(1, s), backend="python")
                self.assertEqual(trace.packets[4], STATES[int(f[s])])
                self.assertEqual(trace.hits, (455,) if f[s] == "1" else ())

    def test_common_exterior(self):
        maps = ["120", "201", "210", "212"]
        ref = program(maps, "000")
        for p in product("01", repeat=3):
            word = "".join(p)
            board = program(maps, word)
            self.assertEqual((board.launch, board.deadline), (677, 1355))
            self.assertEqual(board.row.data[:-3], ref.row.data[:-3])
            self.assertEqual(board.row.data[-3:], word)
            for i in (*range(-200, 2), *range(680, 900)):
                self.assertEqual(board.row[i], int(STOCK[i % 15]))
            s = 1 if mux(word) else 2
            for f in maps:
                s = int(f[s])
            trace = replay(board)
            self.assertEqual(trace.gates, (int(s == 1),) * 211)
            self.assertEqual(trace.hits, (1355,) if s == 1 else ())
            # Completely different eastern context, same certified response.
            other = program(maps, word, "01011" * 240)
            self.assertEqual(replay(other).column, trace.column)

    def test_interventions(self):
        board = program(["120", "201"], "100")
        raw = replay(board, backend="python", extra=70)
        self.assertEqual((board.deadline, raw.hits[0]), (905, 920))
        self.assertEqual(replay(board, edit=(1, 1)).hits, (905,))
        cut = replay(board, flip=True)
        self.assertEqual(cut.hits, (905,))
        self.assertEqual(cut.column[:-1], raw.column[:906])
        self.assertEqual(cut.gates, (0,) + (1,) * 140)
        high = program(["120", "201"], "101")
        self.assertEqual(replay(high).hits, (905,))
        self.assertEqual(replay(high, flip=True).hits, ())

    def test_multiple_generated_gates(self):
        for first in (0, 1, 12, 25):
            pairs = ["01"] * first + ["11", "01", "00", "10", "10"]
            row = stream(pairs)
            deadline = 30 * (first + 1) + 5
            windows = [(t, 0, 1) for t in range(deadline + 2)]
            windows += [(4, 17 + 15*j, 1) for j in range(len(pairs))]
            windows.sort()
            _, bits = sample(row, windows, "python")
            column = "".join(b for b, (_, i, _) in zip(bits, windows) if not i)
            gates = "".join(b for b, (_, i, _) in zip(bits, windows) if i)
            self.assertEqual(column.find("00"), deadline)
            self.assertEqual(gates, "0" * first + "10111")
            _, changed = sample(row, [(t, 0, 1) for t in range(deadline + 2)],
                                "python", flip=(4, 17 + 15*first))
            self.assertNotIn("00", "".join(changed))
        _, clear = sample(stream([]), [(t, 0, 1) for t in range(3000)], "python")
        self.assertEqual("".join(clear), "01111" * 600)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            program(["031"], "100")
        with self.assertRaises(ValueError):
            program([], "1001")
        with self.assertRaises(ValueError):
            replay(program([], "101"), edit=(2, 3))
