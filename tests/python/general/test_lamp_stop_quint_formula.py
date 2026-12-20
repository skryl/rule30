import unittest
from itertools import product

from research.general.lamp_stop import quint, quint_formula as q
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.two.barrington.two_barrington import CYCLES


class Compiler(unittest.TestCase):
    def test_rename(self):
        label = (0, 2, 4, 1, 3)
        for cycle, word in zip(CYCLES, q.WORDS, strict=True):
            for i in range(5):
                s = label[i]
                for c in word:
                    s = quint.ACTIONS[c][s]
                self.assertEqual(s, label[cycle[i]])

    def test_every_state(self):
        f = q.parse("(x & ~y) | (z & 1)")
        for cycle, invert in product(range(6), (False, True)):
            script = list(q.controls(f, cycle, invert))
            for x, y, z in product([False, True], repeat=3):
                letters = q.issue(script, dict(x=x, y=y, z=z))
                value = ((x and not y) or z) ^ invert
                self.assertEqual(len(letters), len(script))
                for state in range(5):
                    got = want = state
                    for op in letters:
                        got = quint.ACTIONS[op][got]
                    if value:
                        for op in q.WORDS[cycle]:
                            want = quint.ACTIONS[op][want]
                    self.assertEqual(got, want)

    def test_errors(self):
        for bad in ("print(x)", "x+1", "x^2", "1.5", "r.attr"):
            with self.assertRaises(ValueError):
                q.parse(bad)
        with self.assertRaises(ValueError):
            q.prepare(q.parse("0"), {}).wire()


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Physical(unittest.TestCase):
    def test_single(self):
        for x in (False, True):
            result = q.prepare(q.parse("x"), {"x": x}).replay(scan=True)
            self.assertEqual(result.hits, (result.date,) if x else ())
            self.assertEqual(result.states[-1], "1" if x else "3")

    def test_wire(self):
        for x, y, flip in product([False, True], repeat=3):
            p = q.prepare(q.parse("v"), {"v": x}, q.parse("v"), {"v": y})
            self.assertEqual(p.wire(), (90, 4904))
            out = p.replay(scan=True, flip=flip)
            self.assertEqual(out.date, 32463)
            self.assertEqual(out.states[p.cut], "1" if x else "3")
            self.assertEqual(out.hits, (out.date,) if (x ^ flip) and y else ())

    def test_nested(self):
        p = q.prepare(q.parse("x & ~y"), dict(x=1, y=0, z=0, p=1), q.parse("z | p"))
        self.assertEqual(p.wire(), (630, 16658))
        self.assertEqual(p.replay(scan=True).hits, (112053,))
