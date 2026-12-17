import unittest

from research.double_relay.watch.double_relay_watch import Layout, State, count, encode, parse, period, read, replay
from research.general.orbits.orbits import sample


class WatchTests(unittest.TestCase):
    def test_paired_word(self):
        for x in (0, 1, 17, 2**120+1):
            for y in (0, 1, 13, 140):
                self.assertEqual(parse(encode(x, y)), (x, y))
        self.assertEqual(parse("111"), (0, 3))
        self.assertEqual(parse(""), (0, 0))
        self.assertEqual(period(1), 2**16)

    def test_source_and_all_physical_digits(self):
        layout = Layout(6, 24)
        for x, y in ((0, 0), (0, 21), (0, 22), (1, 2), (8, 6), (11, 13), (63, 23)):
            with self.subTest(x=x, y=y):
                board = layout.install(x, y)
                result = replay(board)
                q = 1-y % 2
                states = tuple(State("first" if i % 2 == 0 else "second", x, y-i)
                               for i in range(y+1))
                if q:
                    states += (State("test", x, 0),)
                self.assertEqual(result.states, states)
                self.assertEqual(result.outcome, State(
                    "halt" if q and not x else "spin", max(0, x-q), 0))
                self.assertEqual(result.terminal, int(q and not x))
                self.assertEqual(result.packet, 4*result.terminal)
                self.assertEqual(result.hits, (result.date,) if result.terminal else ())
                self.assertTrue(result.clear)
                self.assertEqual(sum(d.closing << i for i, d in enumerate(result.digits)),
                                 (x-q) % (1 << layout.width))
                for i, d in enumerate(result.digits):
                    self.assertEqual(d.tick, count(y)+13*i+11)
                    self.assertEqual(d.site, board.station-9*i-7)
                    self.assertEqual(d.enabled, int(q and x % (1 << i) == 0))

    def test_preactivation_is_one_site(self):
        layout = Layout(5, 20)
        for x in (0, 1, 26, 31):
            even, odd = (layout.install(x, y) for y in (0, 1))
            self.assertEqual(even.row.start, odd.row.start)
            delta = int(even.row.data[::-1], 2) ^ int(odd.row.data[::-1], 2)
            self.assertEqual(delta, 1 << (even.station-1-even.row.start))
            self.assertEqual(replay(even, edit_y=True), replay(odd))
            self.assertEqual(replay(odd, edit_y=True), replay(even))

    def test_two_physical_interventions(self):
        layout = Layout(4, 16)
        for x, y in ((0, 14), (0, 13), (1, 12), (1, 9), (2, 14), (13, 13)):
            board = layout.install(x, y)
            for flip in (False, True):
                q = bool(1-y % 2) ^ flip
                normal = replay(board, edit_y=flip)
                cut = replay(board, edit_y=flip, edit_sign=True)
                self.assertEqual(normal.terminal, int(q and x == 0))
                self.assertEqual(cut.terminal, int(x == 1 or (x == 0 and not q)))
                self.assertEqual(cut.date, normal.date)
                self.assertEqual(cut.hits, (cut.date,) if cut.terminal else ())
                self.assertTrue(cut.clear)
                self.assertEqual(cut.digits[0].closing, normal.digits[0].closing)
                self.assertNotEqual(cut.digits[0].sent, normal.digits[0].sent)
                self.assertEqual(cut.digits[1].enabled, cut.digits[0].sent)

    def test_active_and_spent_support_reader(self):
        board = Layout(5, 31).install(16, 30)
        raw = int(board.row.data[::-1], 2)
        lo = board.row.start
        # No clock or initial counters passed to the reader.
        for t in range(600):
            if t < 31:
                s = State("second" if t % 2 else "first", 16, 30-t)
            elif t == 31:
                s = State("test", 16, 0)
            elif t < 31+13*5+1:
                s = None
            else:
                s = State("spin", 15, 0)
            if s is not None:
                self.assertEqual(read(board.layout, board.station, raw, lo), s)
            raw ^= raw >> 1 | raw >> 2
            lo += 1

    def test_direct_rule_30_samples(self):
        board = Layout(3, 8).install(0, 6)
        trace = replay(board)
        requests = [(count(6), board.station, 2)]
        requests += [(d.tick, d.site, 1) for d in trace.digits]
        requests += [(trace.date, -64, 137)]
        _, windows = sample(board.row, requests, "python")
        self.assertEqual(windows[0], "11")
        self.assertEqual(tuple(windows[1:-1]), ("1",)*3)
        self.assertEqual(int(windows[-1][::-1], 2), 0x1C94C45FFCB049E330AAAAAAAAAAAAAAAAA)

    def test_variable_beat_and_large_operand(self):
        board = Layout(27, 16, beat=3).install(1 << 25, 8)
        trace = replay(board)
        self.assertEqual(trace.outcome, State("spin", (1 << 25)-1, 0))
        self.assertEqual(trace.hits, ())
        self.assertEqual([d.sent for d in trace.digits], [1]*25+[0, 0])
        with self.assertRaises(ValueError):
            replay(board, edit_y=True)

    def test_literal_y_countdown(self):
        layout = Layout(5, 35)
        for x, y in ((0, 0), (0, 1), (0, 12), (0, 31), (1, 29), (17, 24), (30, 34)):
            board = layout.clock(x, y)
            with self.subTest(x=x, y=y):
                self.assertEqual(board.row[board.station-y-1], 0)
                self.assertEqual(board.row[board.station-y], 1)
                trace = replay(board)
                for i in range(y+1):
                    self.assertEqual(trace.states[i],
                                     State("second" if i % 2 else "first", x, y-i))
                self.assertEqual(trace.states[y+1], State("spin" if y % 2 else "test", x, 0))
                self.assertEqual(trace.terminal, int(not (x or y % 2)))
                self.assertEqual(trace.hits, (trace.date,) if trace.terminal else ())
                self.assertTrue(trace.clear)
                self.assertEqual(trace.digits[0].tick, y+12)
                self.assertEqual(trace.digits[0].enabled, int(y % 2 == 0))

    def test_y_zero_pc_switch_and_sign_switch(self):
        layout = Layout(3, 8)
        for x, y in ((0, 5), (0, 6), (1, 7), (1, 0), (4, 2)):
            board = layout.clock(x, y)
            plain, toggled = replay(board), replay(board, edit_y=True)
            self.assertEqual(plain.states[:y], toggled.states[:y])
            self.assertEqual({plain.states[y], toggled.states[y]},
                             {State("first", x, 0), State("second", x, 0)})
            self.assertNotEqual(plain.states[y+1], toggled.states[y+1])
            self.assertNotEqual(plain.digits[0].enabled, toggled.digits[0].enabled)
            self.assertEqual(plain.date, toggled.date)
            self.assertEqual(plain.hits != toggled.hits, x == 0)
            changed = replay(board, edit_y=True, edit_sign=True)
            self.assertEqual(changed.terminal, int(x == 1 or (x == 0 and y % 2 == 0)))
            self.assertTrue(changed.clear)

    def test_phase_compilation_matches_direct_inverse(self):
        layout = Layout(3, 7)
        for y in (0, 2, 6):
            self.assertEqual(layout.clock(6, y, backend="python").row,
                             layout.install(6, y, backend="python").row)
        with self.assertRaises(ValueError):
            Layout(1, 4, 2).clock(0, 1)
        with self.assertRaises(ValueError):
            Layout(1, 1).clock(0, 1)

    def test_invalid_inputs(self):
        for args in ((0, 1), (1, 0), (1, 1, 0), (-1, 1)):
            with self.assertRaises(ValueError):
                Layout(*args)
        for x, y in ((-1, 0), (0, -1), (4, 0), (0, 2)):
            with self.assertRaises(ValueError):
                Layout(2, 2).install(x, y)
        with self.assertRaises(ValueError):
            parse("012")


if __name__ == "__main__":
    unittest.main()
