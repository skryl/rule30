from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.solo_fence_reef.double_relay_bobbin_track_solo_fence_reef import STOCK
from research.double_relay_bobbin_track.solo_fence_reef_letter.double_relay_bobbin_track_solo_fence_reef_letter import (
    CTS, bank, board, expected, replay, sent, source,
)


class LetterTests(TestCase):
    def test_independent_raw_cells(self):
        empty = board("0000")
        a = board("0010")
        self.assertEqual(a.station, 480)
        self.assertEqual(a.hand(2, 6), (40, 824))
        for j in range(-25, 1200):
            self.assertEqual(empty.row[j], int(STOCK[j % 15]))
            self.assertEqual(a.row[j] != empty.row[j], j == a.loc(2) + 3)

    def test_all_gate_pairs(self):
        for pairs in product(("00", "01", "10", "11"), repeat=2):
            b = bank(pairs)
            t = replay(b, backend="python")
            mask = "".join("0" if p == "01" else "1" for p in pairs)
            self.assertEqual(t.mask, mask)
            self.assertEqual(t.initial, sent(mask))
            self.assertEqual(t.appendants, expected(mask))

    def test_parallel_serial_sweeps(self):
        for width in range(1, 5):
            for digits in product("01", repeat=width):
                bits = "".join(digits)
                p, s = board(bits, serial=False), board(bits)
                a, b = replay(p), replay(s)
                self.assertEqual(a.initial, b.initial)
                self.assertEqual(a.appendants, b.appendants)
                i = bits.find("1")
                if i < 0:
                    self.assertEqual(b.source_halt, "cycle")
                    self.assertEqual(a.receiver_11, None)
                    self.assertEqual(b.alarm_00, None)
                    self.assertEqual(a.receiver, b.receiver)
                else:
                    self.assertEqual(a.receiver_11, 4 + 60 * (width + i + 1))
                    self.assertEqual(b.receiver_11, 4 + 60 * width * (width + i + 1))
                    self.assertEqual(a.receiver[:3 * i + 3], expected(bits[:i + 1]))
                    if bits.count("1") == 1:
                        self.assertEqual(b.source_halt, 10 * width + 3 * i + 4)

    def test_issued_letter_controls_receiver(self):
        row = board("0010")
        t = replay(row, backend="python")
        self.assertEqual((t.sender_11, t.receiver_11, t.alarm_00), (724, 1684, 1685))
        self.assertEqual(t.source_halt, 50)
        self.assertEqual(t.receiver[6:9], "110")
        low = replay(row, edit=2)
        self.assertEqual(low.intervention, (40, 824))
        self.assertEqual(low.receiver[6:9], "100")
        self.assertEqual((low.receiver_11, low.alarm_00), (1689, 1690))
        early = replay(row, edit=1)
        self.assertEqual(early.intervention, (28, 710))
        self.assertEqual(early.receiver[3:6], "110")
        self.assertEqual((early.receiver_11, early.alarm_00), (1444, 1445))

    def test_every_rung(self):
        for k in range(20):
            q = replay(board("0"), edit=0, rung=k)
            self.assertEqual((q.receiver_11, q.alarm_00), (124, 125))
            r = replay(board("1"), edit=0, rung=k)
            self.assertEqual((r.receiver_11, r.alarm_00), (None, None))

    def test_general_mask_is_not_an_exhaustion_alarm(self):
        t = replay(board("101", serial=False))
        self.assertEqual((t.receiver_11, t.alarm_00), (244, 245))
        self.assertEqual(t.source_halt, "phase-2 growth")
        states = list(CTS.states(sent("101"), 35))
        self.assertEqual(states[35], (2, "100"))
        self.assertEqual(source("101")[1], "110100110")

    def test_unbounded_quiet_handoffs(self):
        b = board("000000", serial=False)
        self.assertEqual(replay(b).receiver_11, None)
        for j in range(b.n):
            t = replay(b, edit=j)
            self.assertEqual((t.receiver_11, t.alarm_00),
                             (b.timer(b.n + j), b.timer(b.n + j) + 1))

    def test_validation(self):
        for bits in ("", "02", "x"):
            with self.assertRaises(ValueError):
                board(bits)
        with self.assertRaises(ValueError):
            bank(["010"])
        with self.assertRaises(ValueError):
            replay(board("101"), edit=2)
        with self.assertRaises(ValueError):
            replay(board("101"), edit=0, rung=-1)
