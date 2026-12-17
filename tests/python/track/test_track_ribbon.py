import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program
from research.track.ribbon.track_ribbon import BANKS, install, replay, write
from research.track.signal.track_signal import encode, table


def input_word(active):
    return "".join("00"+bit+"0" for bit in active)+"0"


class RibbonTests(unittest.TestCase):
    def test_contacts(self):
        self.assertEqual(tuple(map(len, BANKS)), (8, 8, 12, 12, 8))
        self.assertEqual(len(set().union(*BANKS)), 48)
        self.assertEqual(write("111100000"), "111111110000010000")
        for w in ("", "10", "010", "01x10"):
            with self.assertRaises(ValueError):
                write(w)
        with self.assertRaises(ValueError):
            replay("11111", remove=True)

    def test_empty_group_stream(self):
        trace = replay("1", backend="python")
        self.assertEqual((trace.stream, trace.release), ("111", 1))
        self.assertEqual(trace.tapes, ("", "", ""))

    def test_literal_signal(self):
        a, rig = install("001000100")
        b, other = install("000000100")
        self.assertEqual(rig, other)
        self.assertEqual((a.start, len(a.left), len(a.data), a.right), (1, 533, 158811, "0"))
        t, z = rig.letters[4]
        self.assertEqual((t, z), (1054, 158588))
        windows = [(t, z-16, 33)]
        _, (first,) = sample(a, windows)
        _, (second,) = sample(b, windows)
        self.assertEqual([i for i, p in enumerate(zip(first, second)) if p[0] != p[1]], [16])

    def test_later_zero_choice(self):
        word = input_word("11001")
        raw, reset = replay(word), replay(word, remove=True)
        self.assertEqual(raw.stream, reset.stream)
        self.assertEqual((raw.before, raw.after), ("00010", "00100"))
        self.assertEqual((reset.before, reset.after), ("01101", "11011"))
        self.assertEqual(reset.change, (1056, 352630))
        self.assertEqual(raw.tapes[0], reset.tapes[0])
        self.assertEqual(raw.tapes[1], "000100000000"+reset.tapes[1])
        self.assertEqual(raw.tapes[2], reset.tapes[2])
        self.assertEqual((raw.records[2][4], raw.records[3][4]), ("10000000", "00000000"))
        self.assertEqual((reset.records[2][4], reset.records[3][4]), ("00000000", "10000000"))
        self.assertEqual((raw.release, reset.release), (1, 0))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "make preload_fast for the complete branch sweep")
    def test_all_four_letter_choices(self):
        for bits in product("01", repeat=4):
            selected = "".join(bits)
            expanded = selected.replace("1", "11")
            trace = replay(input_word(selected))
            self.assertEqual(trace.tapes[0], encode(expanded))
            self.assertEqual(trace.tapes[2], encode(expanded[::2]))
            self.assertEqual(trace.release, int(len(expanded) % 2 == 0))
            if selected.startswith("1"):
                reset = replay(input_word(selected), remove=True)
                shortened = expanded[:1]+expanded[2:]
                self.assertEqual(reset.tapes[2], encode(shortened[::2]))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the three full detector cones")
    def test_fixed_site(self):
        ordinary = replay("001000100", alarm=True)
        other = replay("000000100", alarm=True)
        reset = replay("001000100", remove=True, alarm=True)
        self.assertEqual(ordinary.hit, 498731)
        self.assertEqual((other.horizon, other.hit), (498731, None))
        self.assertEqual((reset.horizon, reset.hit), (498731, None))
        self.assertEqual(reset.change, (1056, 158590))
        self.assertEqual((len(ordinary.tapes[1]), len(reset.tapes[1])), (48, 36))

    def test_source_outcomes(self):
        machine = Program(table("11"))
        for selected, drains in (("11", True), ("01", False), ("11001", True),
                                 ("01001", False), ("1101", False), ("00111", True)):
            states = list(machine.states(encode(input_word(selected)), 4096))
            self.assertEqual(not states[-1][1], drains)
            if not drains:
                self.assertIn(states[-1], states[:-1])


if __name__ == "__main__":
    unittest.main()
