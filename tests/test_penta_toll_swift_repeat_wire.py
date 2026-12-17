import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD
from research.penta_toll_swift.repeat.penta_toll_swift_repeat_pulse import BASE, LEVEL, SPAN, TAPS, Timing, listen
from research.penta_toll_swift.repeat.penta_toll_swift_repeat_wire import ADMIT, LENGTH, feedback, payload, ray, run
from research.general.rule30.rule30 import Row


class DateTests(unittest.TestCase):
    def test_fastest_west_path(self):
        for j in (1, 2, 100, 9**36+20):
            t, x = ray(j)
            self.assertEqual(x-220, LENGTH*j-344-t)
            self.assertEqual(x-t, 8+6*(j-1))
            self.assertEqual(t%2, 1)
        with self.assertRaises(ValueError):
            ray(0)

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            payload("x")
        for modes, delay, word in [("E-", 1, ""), ("-?", 1, ""), ("--", 0, ""), ("--", 1, "01")]:
            with self.assertRaises(ValueError):
                run((("skip", False),)*2, modes, delay, word)
        with self.assertRaises(ValueError):
            listen("2")

    def test_spacing_and_resets(self):
        # Synthetic column for this decoder test. The raw orbit is checked
        # independently by the all-ticks CLI and the Lean trace lemma.
        markers = (0, PERIOD, 2*PERIOD)
        col = ["0"]*(markers[-1]+SPAN+1)
        for k in markers:
            for offset in TAPS:
                col[k+offset] = "1"
            if k != PERIOD:
                col[k+LEVEL] = "1"
        s = "".join(col)
        self.assertEqual(listen(s), Timing((0, 2*PERIOD), (PERIOD,), (0,)))
        self.assertEqual(listen(s[:-1]), Timing((0,), (PERIOD,), ()))
        self.assertEqual(listen(s[1:]), Timing((2*PERIOD-1,), (PERIOD-1,), ()))
        self.assertEqual(listen(s[:SPAN]), Timing((), (), ()))
        col[PERIOD+LEVEL] = "1"
        self.assertEqual(listen("".join(col)), Timing(markers, (), ()))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class WireTests(unittest.TestCase):
    def test_last_high_shadow(self):
        data = payload("01")
        self.assertEqual(data[6:], "100000")
        t, x = ray(2)
        row = Row(data, 8)
        dest = (2*LENGTH-344, 220, 1)
        _, raw = sample(row, [(t, x-1, 2), dest])
        _, edited = sample(row, [dest], flip=(t, x))
        self.assertEqual(raw[0], "11")
        self.assertEqual(raw[1], edited[0])

    def test_input_and_command(self):
        program = (("skip", False), ("stop", False))
        for bit in "01":
            out = run(program, "-E", 1, bit)
            self.assertEqual(out.input_bits, bit)
            self.assertEqual(out.arrivals, "0"+bit)
            self.assertEqual(out.reports, (LENGTH+ANCHOR,) if bit == "1" else ())
            self.assertTrue(set(out.changes) <= {(ADMIT, 220)})

    def test_first_tap_is_low(self):
        # The first held tap comes from slot zero, before the high triple.
        program = (("skip", False), ("triple", False), ("stop", False))
        out = run(program, "-EH", 2, "10")
        self.assertEqual(out.arrivals, "010")
        self.assertEqual(out.taps[3:6], "111")
        self.assertEqual(out.reports, ())

    def test_positive_return(self):
        out = feedback("1")
        self.assertEqual(out.arrivals, "0100000000100")
        self.assertEqual(out.taps[3:6], "111")
        self.assertEqual(out.reports, (10*LENGTH+ANCHOR,))
        self.assertEqual(out.changes, ())


if __name__ == "__main__":
    unittest.main()
