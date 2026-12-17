import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.bobbin_universal.double_relay_bobbin_universal import ENTRY, PROGRAM
from research.general.orbits.orbits import EXE
from research.penta.counter.penta_counter import Symbol
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD
from research.penta_toll_swift.overview.penta_toll_swift import EXAMPLE, FANOUT, HIGH, LOW, install, replay
from research.penta_toll_swift.nine.penta_toll_swift_nine import Nine
from research.penta.triad.penta_triad import Token


class SwiftInputTests(unittest.TestCase):
    def test_invalid(self):
        for kwargs in (dict(program=()), dict(program=(("unknown", 1),)), dict(q=2),
                       dict(b=-1), dict(tail="02"), dict(admissions=(1,))):
            with self.assertRaises(ValueError):
                install(**kwargs)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class SwiftRawTests(unittest.TestCase):
    def test_two_slots(self):
        # First pickup is actually high. In the following slot it reaches both
        # the third western tap and the unclocked detector.
        trial = replay()
        self.assertEqual(trial[1:], ("11", "11", "000001", (2*PERIOD+ANCHOR,)))
        edited = replay(flip=0)
        self.assertEqual(edited.received[0], "0")
        self.assertEqual((edited.taps, edited.alarms), ("000000", ()))

    def test_fanout(self):
        # One high seed at slot 1. The triple supplies slots 2, 3, 4.
        # Slot 4 reports and emits the fourth high, returned at slot 5.
        self.assertEqual([8+i for i, pair in enumerate(zip(LOW, HIGH))
                          if pair[0] != pair[1]], [13])
        lo = replay(LOW, FANOUT)
        hi = replay(HIGH, FANOUT)
        self.assertEqual(lo[1:], ("00000", "00000", "0"*15, ()))
        self.assertEqual(hi[1:], ("11111", "11111", "000111000000001", (8*PERIOD+ANCHOR,)))
        for trial in (lo, hi):
            self.assertEqual(trial.received[1:], trial.taps[3:6]+trial.taps[14])
        # Inverting only the first pickup reverses the final detector in
        # both cases. Two spurious highs survive the high-to-low edit.
        up = replay(LOW, FANOUT, flip=0, full=False)
        down = replay(HIGH, FANOUT, flip=0, full=False)
        self.assertEqual(up[1:], ("01111", *hi[2:]))
        self.assertEqual(down[1:], ("11101", "01101", "0"*15, ()))

    def test_gate(self):
        # The first two *actual* headers of the fixed interpreter with Nine.
        dummy = Token("base", Symbol("answer", ENTRY, False, ""))
        cards, enabled = Nine(PROGRAM, dummy).installation(2)
        self.assertEqual(cards, (("choose", False),)*2)
        self.assertEqual(enabled, (False, False))
        off = replay(program=cards, admissions=enabled)
        self.assertEqual((off.received, off.taps, off.alarms), ("00", "000000", ()))
        on = replay(program=cards, full=False)
        self.assertEqual(on.received[0], "1")
        self.assertEqual(on.taps, "000001")

    def test_preserve_phase(self):
        # With incoming 1 and initial phase 0, toggle the phase even though
        # the *next* pickup is closed. replay checks every packet bit.
        program = (("triple", True), EXAMPLE[1])
        kwargs = dict(program=program, b=1, admissions=(False, True), full=False)
        auto = replay(**kwargs)
        self.assertEqual(auto.taps, "111000")
        self.assertEqual(auto.alarms, ())
        if auto.backend != "scalar":
            self.assertEqual(auto[1:], replay(backend="scalar", **kwargs)[1:])
