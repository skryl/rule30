"""Moving five-state interface, one-hot command sites and a generated control."""

from itertools import permutations
import unittest

from research.general.lamp_stop import quint
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Quint(unittest.TestCase):
    def verify(self, script, state, **kwargs):
        result = quint.replay(script, state, **kwargs)
        values = [state]
        for op in script:
            values.append(quint.ACTIONS[op][values[-1]])
        self.assertEqual(result.actions, script)
        self.assertEqual(result.states, "".join(map(str, values)))
        self.assertEqual(result.marks, "".join(str(int(s == 0)) for s in values))
        self.assertEqual(result.second, "".join(str(int(s == 2)) for s in values))
        for pin, s in zip(result.pins, values):
            if s in (1, 3):
                self.assertEqual(pin, str(int(s == 1)))
        return result

    def test_all_permutations(self):
        lengths = set()
        for p in permutations(range(5)):
            script = quint.code(p)
            lengths.add(len(script))
            actual = quint.IDENTITY
            for op in script:
                actual = tuple(quint.ACTIONS[op][i] for i in actual)
            self.assertEqual(actual, p)
        self.assertEqual(lengths, {9})

    def test_physical_register(self):
        for i in range(5):
            self.verify("IQPPI", i, j=i-3, east="110010", backend="python")
            self.verify("PIQQIIQP", i, j=13-i, east="0011011")

    def test_common_west(self):
        for j in (0, 7):
            script = "IQP"
            rows = [quint.install(script, s, j=j) for s in range(5)]
            self.assertEqual(len({x.data[:-14] for x in rows}), 1)
            self.assertEqual(len({x.data[-14:] for x in rows}), 5)
            x = rows[0]
            self.assertEqual(x.start, j-13-132*len(script))
            self.assertEqual(x[j+1], 0)
            self.assertEqual(x[x.start-1], int(j % 2 == 0))

    def test_single_site_branch(self):
        normal = self.verify("IQP", 1)
        self.assertEqual(normal.states, "1110")
        other = self.verify("P", 3)
        edited = quint.replay("IQP", 1, flip=(60, -28))
        self.assertEqual(edited.words[:3], normal.words[:3])
        self.assertEqual(edited.words[3:], other.words[1:])
        self.assertEqual(edited.marks, "0000")
        self.assertEqual(edited.actions, normal.actions)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_many_compiled_permutations(self):
        sequence = list(permutations(range(5)))[::13]
        script = "".join(quint.code(p) for p in sequence)
        actual = self.verify(script, 4, j=12*len(script)+2, east="010011")
        states = [4]
        for p in sequence:
            states.append(p[states[-1]])
        self.assertEqual(actual.states[::9], "".join(map(str, states)))

    def test_empty_and_invalid(self):
        self.assertEqual(quint.replay("").marks, "1")
        with self.assertRaises(ValueError):
            quint.install("A")
        with self.assertRaises(ValueError):
            quint.install("", 6)
        with self.assertRaises(ValueError):
            quint.code((1, 1, 2, 3, 4))
