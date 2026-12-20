"""Binary Quint instructions and the all-ticks register detector."""

from itertools import permutations
import unittest

from research.general.lamp_stop import quint, quint_binary, quint_alarm
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Binary(unittest.TestCase):
    def test_fixed_length(self):
        for perm in permutations(range(5)):
            word = quint_binary.code(perm)
            self.assertEqual(len(word), 10)
            state = quint.IDENTITY
            for op in word:
                state = tuple(quint_binary.ACTIONS[op][i] for i in state)
            self.assertEqual(state, perm)

    def verify(self, script, state, **options):
        obs = quint_binary.replay(script, state, **options)
        states = [state]
        for op in script:
            states.append(quint_binary.ACTIONS[op][states[-1]])
        self.assertEqual(obs.actions, script)
        self.assertEqual(obs.states, "".join(map(str, states)))
        self.assertEqual(obs.marks, "".join(str(int(i == 0)) for i in states[1:]))
        return obs

    def test_physical(self):
        for i in quint.IDENTITY:
            self.verify("01", i, j=i-3, east="1101", backend="python")
            self.verify("10", i, j=7-i, east="010001")
        self.verify("", 0)

    def test_actual_single_site(self):
        for j in (-7, 12):
            first = [quint_binary.install("010", s, j=j) for s in quint.IDENTITY]
            self.assertEqual(len({x.data[:-14] for x in first}), 1)
            for s, x in enumerate(first):
                y = quint_binary.install("110", s, j=j)
                self.assertEqual(x.start, j-13-308*3)
                self.assertEqual(x.start, y.start)
                self.assertEqual(x[x.start-1], int(j % 2 == 0))
                self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data))
                                  if a != b], [j-14])

    def test_later_command(self):
        normal = self.verify("001011", 3)
        other = self.verify("000011", 3)
        forced = quint_binary.replay("001011", 3, flip=(140, -70))
        self.assertEqual(normal.states, "3203214")
        self.assertEqual(forced.actions, normal.actions)  # read before flip
        self.assertEqual(forced.words, other.words)
        self.assertEqual(forced.marks, other.marks)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            quint_binary.code([0]*5)
        with self.assertRaises(ValueError):
            quint_binary.install("Q")
        with self.assertRaises(ValueError):
            quint_alarm.install("1")
        with self.assertRaises(ValueError):
            quint_alarm.install("0", 5, binary=True)


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Alarm(unittest.TestCase):
    def test_all_five(self):
        for binary in (False, True):
            for c in (False, True):
                for s in quint.IDENTITY:
                    out = quint_alarm.replay("", s, binary=binary, polarity=c, east="10100")
                    accepts = (s in (1, 4) if binary else s == 3) == c
                    self.assertEqual(out.states, str(s))
                    self.assertEqual(out.input_bit, int(not accepts))
                    self.assertEqual(out.hits, (out.date,) if accepts else ())

    def test_generated_branch(self):
        j = quint_alarm.origin(3)
        first = quint_alarm.replay("IQI", 1, scan=True)
        forced = quint_alarm.replay("IQI", 1, scan=True, flip=(60, j-24-4))
        self.assertEqual((first.states, first.hits), ("1111", ()))
        self.assertEqual((forced.states, forced.hits), ("1113", (18819,)))

    def test_generated_command(self):
        j = quint_alarm.origin(2, True)
        first = quint_alarm.replay("01", 3, binary=True, scan=True)
        forced = quint_alarm.replay("01", 3, binary=True, scan=True, flip=(70, j-28-14))
        self.assertEqual((first.states, first.hits), ("321", (22471,)))
        self.assertEqual((forced.states, forced.hits), ("320", ()))

    def test_same_receiver(self):
        j = quint_alarm.origin(2, True)
        a = quint_alarm.install("01", 3, binary=True)
        b = quint_alarm.install("11", 3, binary=True)
        self.assertEqual((a.start, a.left, a.right), (b.start, "01", "0"))
        self.assertEqual([a.start+i for i, (u, v) in enumerate(zip(a.data, b.data))
                          if u != v], [j-14])
