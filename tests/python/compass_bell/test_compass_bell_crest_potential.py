"""Check finite phase potentials, local observations and passive frame paths."""
import unittest
from itertools import product

from research.compass_bell.crest_potential import compass_bell_crest_potential as a
from research.general.rule30.rule30 import Program, words


class PotentialTest(unittest.TestCase):
    def test_solver(self):
        for x, y in product(words(3), repeat=2):
            p = Program((x, y, "1"))
            solutions = set()
            for free, u, v in product(range(3), repeat=3):
                weight = (len(x) % 3, len(y) % 3, free)
                phi = (0, u, v)
                if all((phi[r]+sum(weight[(r+i) % 3] for i, b in enumerate(rule) if b == "1")) % 3
                       == phi[(r+len(rule)) % 3] for rule in (x, y) for r in range(3)):
                    solutions.add(a.Law(weight, phi))
            got = set(a.candidates(p, 2))
            self.assertTrue(got <= solutions)
            self.assertEqual({g.weight for g in got}, {s.weight for s in solutions})
            if not solutions:
                with self.assertRaises(ValueError):
                    a.find(p, 2)
        with self.assertRaises(ValueError):
            a.find(a.EXAMPLE, 4)

    def test_generations(self):
        for rules in [("1",), ("10", "01", ""), ("011", "101", ""),
                      ("10", "1101101", ""), ("101000", "11", "101000", ""),
                      a.EXAMPLE.rules]:
            p = Program(rules)
            mark = len(rules)-1
            graph = a.routing(p, mark)
            height = max(map(len, graph[1]))
            self.assertLessEqual(height, len(rules)**2)
            for w in words(5):
                _, first = a.source(p, mark, w, height)
                for d in range(height):
                    if first is not None and d > first:
                        break
                    self.assertEqual(a.project(p, graph[0], w, d), a.padded.frame(p, w, d))
                bits = a.requests(p, graph, w)
                if first is None:
                    self.assertNotIn("1", bits)
                else:
                    self.assertLessEqual(a.padded.offset(p, len(w), first), bits.index("1"))
                    self.assertLess(bits.index("1"), a.padded.offset(p, len(w), first+1))

    def test_turn(self):
        law, tables = a.routing(a.EXAMPLE, 3)
        self.assertEqual(law, a.Law((0, 1, 0, 3), (0, 0, 1, 1)))
        self.assertEqual([list(map(len, table)) for table in tables],
                         [[4, 9, 12], [4, 9, 12], [4, 9, 12, 16], [4, 9, 13, 16]])
        self.assertEqual(a.labels(a.EXAMPLE, law, "10"), ([(0, 2)], 1))
        self.assertEqual(a.labels(a.EXAMPLE, law, "01"), ([(1, 2)], 2))
        for w, expect in (("01", (3, 2, 2871, 2900)), ("10", (None,) * 4)):
            slots = a.requests(a.EXAMPLE, (law, tables), w)
            row = a.scope.board(a.address(slots, w))
            self.assertEqual(len(row.data), 148786)
            _, rows = a.sample(row, [(t, -2, 20) for t in range(3150)], "python")
            sign = next((i for i, r in enumerate(rows) if r[15:] == "11101"), None)
            alarm = next((i for i, r in enumerate(rows) if r[:4] == "0011"), None)
            self.assertEqual((*a.source(a.EXAMPLE, 3, w, 4), sign, alarm), expect)

    def test_reader(self):
        result = a.replay(Program(("10", "01", "")), 2, "100", 2, "python")
        self.assertEqual((result.height, result.generation, result.sign), (3, 2, 2585))
        self.assertEqual(len(result.decoded), 3)


if __name__ == "__main__":
    unittest.main()
