from itertools import product
from random import Random
from unittest import TestCase, skipUnless

from research.general.complexity import uniform as u
from research.general.orbits.orbits import EXE


def nand(bits, flip):
    row = [int(a) ^ int(b) for a, b in zip(bits, flip, strict=True)]
    while len(row) > 1:
        row = [1-(a & b) for a, b in zip(row[::2], row[1::2])]
    return row[0]


class UniformTest(TestCase):
    def test_witness(self):
        u.verify()
        u.check_data()
        self.assertEqual(len(u.words()), 120**2)
        self.assertLessEqual(max(u.words()[mode[:2]].count('X') for mode in u.modes()), 4)

    def test_every_pair(self):
        for pair, word in u.words().items():
            self.assertEqual(len(word), 18)
            for b in (0, 1):
                g = u.ID
                for c in word.replace("X", str(b)):
                    g = u.compose(g, u.UPDATE[int(c)])
                self.assertEqual(g, pair[b])

    def test_symbolic(self):
        rng = Random(955)
        for depth in range(6):
            n = 2**depth
            for _ in range(5):
                bits, flip = ("".join(rng.choices("01", k=n)) for _ in range(2))
                cmd = u.command_word(bits, flip)
                self.assertEqual(len(cmd), 18*n*n)
                i = 2
                for c in cmd:
                    i = u.UPDATE[int(c)][i]
                self.assertEqual(i == 2, nand(bits, flip))

    def test_addressing(self):
        rng = Random(400)
        for depth in range(3):
            n = 2**depth
            bits, flip = ("".join(rng.choices("01", k=n)) for _ in range(2))
            cmd = u.command_word(bits, flip)
            row = u.centered(cmd)
            t = 12 + 122040*n*n
            self.assertEqual(row.start, -t)
            self.assertEqual(len(row.data), 2*t+1)
            east = 9586*len(cmd)
            sites = [0, 2*t, *range(east-2, east+39)]
            sites += [rng.randrange(2*t+1) for _ in range(500)]
            sites += [3030+9586*i for i in range(len(cmd))]
            for j in sites:
                pin = u.wire(depth, j, lambda i: (str(i), int(flip[i])))
                bit = bits[int(pin)] if isinstance(pin, str) else str(pin)
                self.assertEqual(row.data[j], bit)

    def test_one_path(self):
        visited = []

        def leaf(i):
            visited.append(i)
            return "a", False

        d = 2000
        self.assertEqual(u.wire(d, 2*u.ticks(d), leaf), 0)
        self.assertFalse(visited)
        u.wire(d, 3030, leaf)
        self.assertEqual(visited, [2**d-1])

    def test_rejections(self):
        for word, mask in [("", ""), ("abc0", ""), ("000", ""), ("01", "1"), ("10", "??")]:
            self.assertRaises(ValueError, u.command_word, word, mask)
        self.assertRaises(ValueError, u.centered, "")
        self.assertRaises(ValueError, u.amount, -1)
        for j in (-1, u.amount(2)):
            self.assertRaises(IndexError, u.path, 2, j)
        for j in (-1, 2*u.ticks(2)+1):
            self.assertRaises(IndexError, u.wire, 2, j, None)

    @skipUnless(EXE.is_file(), "build orbit_fast to evolve the full light cones")
    def test_orbit(self):
        for a, b in product("01", repeat=2):
            cmd = u.command_word(a+b)
            self.assertEqual(u.run(cmd)[1], int(a+b != '11'))


class Example:
    """Read the selector, then OR or AND the selected pair of literals."""
    @staticmethod
    def query(s):
        return "x" if s is None else "ab"[s]

    @staticmethod
    def existential(s, b):
        return s is None and b

    @staticmethod
    def next(s, b, child):
        return child if s is None else b

    @staticmethod
    def finish(s):
        return s


class AlternatingTest(TestCase):
    def test_all_branches(self):
        leaf = u.alternating(Example, None, 2)
        literals = [leaf(i) for i in range(256)]
        for x, a, b in product((0, 1), repeat=3):
            assignment = {"x": x, "a": a, "b": b}
            bits = "".join(str(assignment.get(k, k)) for k, _ in literals)
            mask = "".join(str(int(s)) for _, s in literals)
            self.assertEqual(nand(bits, mask), (a | b) if x else (a & b))

    def test_command_projection(self):
        # All 4,608 physical commands at horizon 1, with a symbolic query.
        leaf = u.alternating(Example, None, 1)
        script = [u.at_command(4, k, leaf) for k in range(u.amount(4))]
        self.assertEqual(set(script), {0, 1, "x"})
        for x in range(2):
            i = 2
            for k in script:
                i = u.UPDATE[x if k == "x" else k][i]
            self.assertEqual(i == 2, x)

    def test_boundaries(self):
        self.assertEqual(u.alternating(Example, True, 0)(0), (1, False))
        self.assertRaises(IndexError, u.alternating(Example, None, 1), 16)
        self.assertRaises(ValueError, u.alternating, Example, None, -1)
