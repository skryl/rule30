from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.rule30.rule30 import Program
from research.track.terminal.track_terminal import CODES, Listener, Samples, moving, reports, source


class TestTrackTerminal(TestCase):
    def test_ordinary_rule30_data_taps(self):
        program = Program(("1",))
        # The physical end search sees a spurious empty on each command.
        observed = moving(program, "1", 2)
        self.assertEqual(observed, Samples("0101", "011011"))
        self.assertEqual(observed, source(program, "1", 2))
        # An internal low tests both data cells before the empty marker.
        self.assertEqual(moving(program, "10", 1), Samples("001", "01011"))

    def test_first_half_and_period(self):
        program = latch("010").program
        data = source(program, encode("0"), 80)
        self.assertEqual(len(data.flags), 144)
        self.assertEqual(len(data.raw), 280)
        self.assertEqual(data.flags[:72], data.flags[72:])
        self.assertEqual(data.raw[:140], data.raw[140:])
        self.assertEqual(data.flags[66:81], "1"+"0"*13+"1")
        self.assertEqual(data.raw[128:157], "11"+"10"*5+"0"+"10"*7+"11")
        self.assertEqual(list(reports(data.flags, raw=False)), [66])
        self.assertEqual(list(reports(data.raw)), [128, 129])

    def test_after_any_restart(self):
        data = source(latch("010").program, encode("0"), 160)
        for raw, bits, period, width in ((False, data.flags, 72, 15),
                                         (True, data.raw, 140, 29)):
            for start in range(period):
                first = next(reports(bits[start:start+period+width-1], raw=raw))
                self.assertLess(first, period)

    def test_same_empty_count_different_answer(self):
        program = latch("010").program
        stop = source(program, encode("00000"), 400)
        live = source(program, encode("00100"), 400)
        self.assertEqual([w.flags.count("1") for w in (stop, live)], [36, 36])
        self.assertEqual(next(reports(stop.flags, raw=False)), 818)
        self.assertEqual(next(reports(stop.raw)), 1571)
        self.assertEqual(list(reports(live.flags, raw=False)), [])
        self.assertEqual(list(reports(live.raw)), [])
        self.assertEqual(list(program.states(encode("00100"), 184))[-1],
                         (0, encode("00100")))

    def test_two_searches_recover_the_new_queue(self):
        for n in range(1, 5):
            for word in map("".join, product("01", repeat=n)):
                table = latch("010").program
                tape = encode(word)
                states = list(table.states(tape, 120))
                new = [states[i+1][1] for i, (phase, w) in enumerate(states[:-1])
                       if w[0] == "1" and table.rules[phase]]
                data = source(table, tape, 120)
                pieces, s = [], 0
                for b in data.flags:
                    if b == "1":
                        pieces.append("")
                        s += 2
                    else:
                        code = "0" if data.raw[s] == "0" else "10"
                        if pieces:
                            pieces[-1] += code
                        s += len(code)
                self.assertEqual(s, len(data.raw))
                self.assertEqual(pieces[:-1], ["".join(map(CODES.get, w)) for w in new[:-1]])

    def test_window_width(self):
        with self.assertRaises(ValueError):
            Listener().feed("2")
        for raw, bits in ((True, "11"+"0"*25+"11"), (False, "1"+"0"*13+"1")):
            self.assertEqual(list(reports(bits[:-1], raw=raw)), [])
            self.assertEqual(list(reports(bits, raw=raw)), [0])
