from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.solo_fence_reef.double_relay_bobbin_track_solo_fence_reef import EMIT, STOCK, mux
from research.double_relay_bobbin_track.solo_fence_reef_reply.double_relay_bobbin_track_solo_fence_reef_reply import listen, program, replay


class ReplyTests(TestCase):
    def test_finite_listener(self):
        for b in ("0", "1"):
            for pre in ("", "101", "01111" * 500):
                raw = pre + "00" + "1111010000" + b + "011010" * 20
                values = tuple(listen(raw))
                self.assertTrue(all(v is None for v in values[:len(pre) + 12]))
                self.assertEqual(set(values[len(pre) + 12:]), {int(b)})

    def test_three_inputs(self):
        for raw in product("01", repeat=3):
            pins = "".join(raw)
            board = program([], pins)
            trace = replay(board, backend="python", extra=110)
            self.assertEqual((board.launch, board.call), (257, 515))
            self.assertEqual(trace.column[:board.call], "01111" * 103)
            self.assertEqual(trace.column[board.call:board.call + 12], "001001010010")
            self.assertEqual(trace.answer, mux(pins))
            self.assertEqual(trace.answer, trace.caps[-3] >> 6 & 1)

    def test_ternary(self):
        for f in EMIT:
            for pins in ("100", "101"):
                board = program([f], pins)
                trace = replay(board, backend="python")
                self.assertEqual(trace.answer, int(f[1 if mux(pins) else 2] == "1"))
                self.assertEqual(len(trace.caps), 163)

    def test_true_selector_edit(self):
        maps = ["120", "201"]
        a = program(maps, "100")
        b = program(maps, "101")
        self.assertEqual(a.row.data[:-1], b.row.data[:-1])
        self.assertEqual((a.launch, a.call, a.landing), (512, 1025, 60))
        for i in (*range(-300, 62), *range(515, 890)):
            self.assertEqual(a.row[i], int(STOCK[i % 15]))
        base = replay(a)
        edited = replay(a, flip=True)
        second = replay(b)
        self.assertEqual((base.header, edited.header, second.header), (0x44, 0x84, 0x24))
        self.assertEqual((base.answer, edited.answer, second.answer), (0, 1, 1))
        self.assertEqual(base.column[:-1], edited.column[:-1])
        self.assertEqual(edited.column, second.column)
        self.assertEqual(edited.packets, base.packets)
        self.assertEqual(base.packets[-1], "011")
        self.assertEqual(second.packets[-1], "001")

    def test_eastern_material(self):
        maps = ["102", "120", "211", "201", "210"]
        example = program(maps, "010")
        reference = replay(example)
        for suffix in ("0" * 1500, "1" * 1600, "011001110101" * 150):
            altered = replay(program(maps, "010", suffix))
            self.assertEqual(altered.column, reference.column)
            self.assertEqual(altered.answer, reference.answer)
            self.assertEqual(altered.packets, reference.packets)
        with self.assertRaises(ValueError):
            program(["009"], "010")
