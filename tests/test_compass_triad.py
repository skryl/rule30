from itertools import product
from unittest import TestCase

from research.compass.triad import compass_triad as t
from research.general.rule30.rule30 import Program, words


def literal(program, mark, phase, tape):
    """A raw pass of the binary source, with the current phase on the head."""
    seen = False
    output = []
    for bit in tape:
        if bit == "1":
            seen |= phase == mark
            output.append(program.rules[phase])
        phase = (phase+1) % 3
    return seen, phase, "".join(output)


class TestCompassTriad(TestCase):
    def test_source(self):
        for rules in product(words(2), repeat=3):
            program = Program(rules)
            for mark in range(3):
                table = t.Table.compile(program, mark)
                for phase in range(3):
                    for word in words(3):
                        start = t.encode((phase+2-mark) % 3, word)
                        hit, q, w = literal(program, mark, phase, word)
                        self.assertEqual(2 in start[1], hit)
                        self.assertEqual(table.step(*start), t.encode((q+2-mark) % 3, w))

    def test_all_short(self):
        for rules in product(words(2), repeat=3):
            program = Program(rules)
            for mark in range(3):
                table = t.Table.compile(program, mark)
                for word in words(4):
                    state = t.encode((2-mark) % 3, word)
                    result = t.classify(table, state)
                    self.assertLessEqual(result.limit, t.fuel(word.count("1")))
                    q, w = 0, word
                    first = None
                    for i in range(max(7, result.first or 0)+1):
                        seen, q, w = literal(program, mark, q, w)
                        if seen:
                            first = i
                            break
                    self.assertEqual(result.first, first)

    def test_growth_obstruction(self):
        self.assertEqual(t.five(), (498, 288, 150, 24, 12, 0))

    def test_growing_silent(self):
        p = Program(("0101100100", "0010", ""))
        d = t.decide(p, 2, "110")
        self.assertEqual((d.case, d.limit, d.first), ("forced stream", 12, None))
        self.assertEqual(t.decide(p, 2, "110110").first, 1)
        self.assertEqual(t.decide(p, 2, "100").first, 2)
        table, state = t.Table.compile(p, 2), t.encode(0, "110")
        for n in (2, 5, 11, 20, 41, 83, 164, 329, 659, 1316):
            self.assertEqual(len(state[1]), n)
            self.assertNotIn(2, state[1])
            state = table.step(*state)

    def test_tree(self):
        table = t.Table((1, 2, 0), ((2, 0, 1), (0,), ()))
        tree = t.Tree(table)

        def text(node):
            if node == tree.EMPTY:
                return ()
            if node < 3:
                return (node,)
            a, b = tree.nodes[node]
            return text(a)+text(b)

        for p in range(3):
            for w in product(range(3), repeat=5):
                q, u = tree.step(p, tree.build(w))
                self.assertEqual((q, text(u)), table.step(p, w))
                self.assertEqual(tree.marks[u], 2 in text(u))

    def test_deleting(self):
        table = t.Table((1, 0, 0), ((), (0,), ()))
        result = t.classify(table, (1, tuple(int(c) for c in "10011010010")))
        self.assertEqual(result.case, "run deletion")
        self.assertEqual(result.first, 4)

    def test_malformed(self):
        for rules, mark, word in ((("",), 0, ""), (("", "", ""), 3, ""), (("0", "1", ""), 2, "x")):
            with self.assertRaises(ValueError):
                t.decide(Program(rules), mark, word)
