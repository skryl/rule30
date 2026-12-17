import unittest

from research.compass_queue.flare_cut import compass_queue_flare_cut as cut
from research.compass_queue.flare_grove import compass_queue_flare_grove as grove
from research.compass_queue.flare_panel import compass_queue_flare_panel as panel
from research.compass_bell.crest_relay.compass_bell_crest_relay import tape
from research.compass_queue.flare_column.compass_queue_flare_column import clock_break, replay, watch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class Column(unittest.TestCase):
    def test_clock(self):
        base = "01111011111"
        for i in range(11):
            cycle = base[i:]+base[:i]
            self.assertIsNone(clock_break(iter(cycle*1000)))
        self.assertEqual(clock_break(base*3+"0111100"), (39, "1", "0"))
        self.assertEqual(clock_break(base+"1"), (11, "0", "1"))
        self.assertEqual(replay("10").missed, 325)
        self.assertIsNone(replay("0011").missed)
        with self.assertRaises(ValueError):
            clock_break("-")

    def test_reader(self):
        self.assertIsNone(watch(""))
        self.assertIsNone(watch("0"))
        self.assertIsNone(watch("01111011111"*99))
        self.assertEqual(watch("00"), 1)
        self.assertEqual(watch(iter("010011")), 3)
        with self.assertRaises(ValueError):
            watch("2")

    def test_panel(self):
        for word in words(5):
            a = replay(word)
            self.assertEqual(a.pair, None if a.command is None else 39+286*(a.command//3))
        self.assertIsNone(replay("0011").pair)
        self.assertEqual(replay("0101").pair, 39)
        self.assertEqual(replay("10", backend="python").pair, 325)

    def test_generated(self):
        self.assertEqual(replay("01110", "cut").pair, 4615)
        self.assertIsNone(replay("01111", "cut").pair)
        self.assertEqual(replay("0001", "grove").pair, 26923)
        self.assertIsNone(replay("0", "grove").pair)

    def test_edited_history(self):
        for row, t, expected in (
            (panel.board("10"), 24, 39),
            (panel.board("10"), 310, None),
            (panel.board("0011"), 310, 325),
            (cut.board(tape("0111", "0")), 4600, None),
            (cut.board(tape("0111", "1")), 4600, 4615),
            (grove.install("0001"), 26908, None),
            (grove.install("0000"), 26908, 26923),
        ):
            with self.subTest(t=t, expected=expected):
                _, bits = sample(row, ((i, 2, 1) for i in range(t+600)), flip=(t, 10))
                self.assertEqual(watch(bits), expected)

    def test_bad_input(self):
        for w, mode in [("1", "cut"), ("", "grove"), ("011", "grove"), ("2", "panel")]:
            with self.assertRaises(ValueError):
                replay(w, mode)
