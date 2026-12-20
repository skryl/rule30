"""The five-state transformation monoid, including the irreversible instruction."""

from itertools import product
import unittest

from research.general.lamp_stop import quint, quint_merge as q, quint_alarm
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Merge(unittest.TestCase):
    def test_all_transformations(self):
        words = set()
        for f in product(range(5), repeat=5):
            script = q.code(f)
            self.assertEqual(len(script), 14)
            state = quint.IDENTITY
            for op in script:
                state = tuple(q.ACTIONS[op][s] for s in state)
            self.assertEqual(state, f)
            words.add(script)
        self.assertEqual(len(words), 3125)

    def test_ordinary_orbit(self):
        script = "IEPQE"
        for i in quint.IDENTITY:
            values = [i]
            for op in script:
                values.append(q.ACTIONS[op][values[-1]])
            states = "".join(map(str, values))
            actual = q.replay(script, i, j=i-3, east="11001", backend="python")
            self.assertEqual(actual.states, states)
            self.assertEqual(actual.actions, script)

    def test_single_cell_erasure(self):
        left = q.install("EQ", 1)
        right = q.install("EQ", 3)
        self.assertEqual([left.start+i for i, (a, b) in enumerate(zip(left.data, right.data))
                          if a != b], [-4])
        normal, forced = q.replay("EQ", 1), q.replay("EQ", 1, flip=(0, -4))
        self.assertEqual(normal.states, "111")
        self.assertEqual(forced.words[1:], normal.words[1:])
        self.assertEqual(q.replay("EQ", 3).states, "311")

    def test_invalid(self):
        with self.assertRaises(ValueError):
            q.code((0, 1, 2))
        with self.assertRaises(ValueError):
            q.code((0, 1, 2, 3, 5))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_reset_and_alarm(self):
        for s in quint.IDENTITY:
            script = q.code((0,)*5)
            self.assertEqual(q.replay(script, s).states[-1], "0")
        a = quint_alarm.replay("E", 3)
        self.assertEqual((a.states, a.hits), ("31", ()))
        b = quint_alarm.replay("E", 3, polarity=False)
        self.assertEqual(b.hits, (b.date,))
