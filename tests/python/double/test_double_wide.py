from itertools import product
from unittest import TestCase

from research.double.counter.double_counter import (BASE, State, decode, install, read_mask, replay, six_read,
                            terminal, whole_step)
from research.double.port.double_port import b_delay, c_delay
from research.general.orbits.orbits import sample


class Wide(TestCase):
    def test_terminal_words(self):
        # From #eval (Wide.compiler Mask.base).terminal Mask.base s in Lean.
        for s, word in [
            (State(0, 0, 0),
             "804edad836642ab1a19e5dbc19ccab23dcf0a9c8acc416f72bcc18666df6dc7eff6f806f75554a7"),
            (State(9, 5, 2),
             "804ed8735d7e0a0b1788bbce49fe7fd0f53e63c5d48c05d31aef47ac49b46e328011a670f08181d9"
             "bdaefb5ab0d52a7")
        ]:
            self.assertEqual(int(terminal(s, wide=True).data[::-1], 2), int(word, 16))

    def test_each_phase(self):
        for a, (b, c, m) in product(range(16), [
                (0, 0, 0), (2, -3, BASE), (-1, 1, 0xfffe), (0, 4, 0xffff)]):
            s = State(a, b, c, m)
            row = install(s, wide=True)
            self.assertEqual(s.port(True) >> 2, s.port())
            self.assertEqual(int(row.data[-30:][::-1], 2), s.port(True))
            self.assertEqual(row.start+len(row.data)-30, s.position(wide=True))
            self.assertEqual(read_mask(row), m)
            self.assertEqual(decode(row), s)
            self.assertTrue(whole_step(s, wide=True))
            self.assertLessEqual(b_delay(a), 46)
            self.assertLessEqual(max(c_delay(a, m)), 39)
            dates = s.events()
            first = min(dates)-4
            r = replay(s.at(first), max(dates)-first+3, wide=True)
            self.assertEqual(r.reports, {64*(t-first): tag for t, tag in dates.items()})

    def test_reference(self):
        for state in (State(0, 0, 0), State(5, -2, 0, 0xffff), State(9, 5, 2)):
            row = install(state, wide=True)
            self.assertEqual(row, install(state, "python", wide=True))
            self.assertEqual(state, decode(row, "python"))
            self.assertEqual(replay(state, 6, "python", wide=True), replay(state, 6, wide=True))

    def test_window_alias(self):
        # The eight-tick narrow alarm would fire prematurely on this wider layout.
        row = install(State(9, 5, 2).at(-1), wide=True)
        _, raw = sample(row, [(t, 0, 1) for end in (98, 384) for t in range(end-8, end+1)])
        early, joint = "".join(raw[:9]), "".join(raw[9:])
        self.assertEqual(early[-8:], "11101001")
        self.assertEqual(joint[-8:], early[-8:])
        self.assertEqual((six_read(early), six_read(joint)), (0, 3))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install(State(1, 2, 3), guarded=True, wide=True)
        with self.assertRaises(ValueError):
            six_read("11101001")
