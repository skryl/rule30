import unittest
from collections import deque

from research.penta.overview.penta_compiler import Compiler, Graph, Machine, SIGNAL, SLOT, compile_two, replay, uncut
from research.penta.counter.penta_counter import Entry, encode


class PentaTest(unittest.TestCase):
    def test_both_carries(self):
        g = Graph()
        for b, row in enumerate(SLOT):
            for d, slot in enumerate(row):
                for q, trace in enumerate(SIGNAL):
                    n = g.leaf(slot)
                    m = Machine(g, g.leaf("234"))
                    for phase in map(int, trace):
                        self.assertTrue(all(g.digit(n, i) != 4 for i in range(g.length[n])))
                        t, n = m.sweep(phase, n)
                        self.assertEqual(t, phase)
                    self.assertEqual(n, d + 1 if b == q else 0)

    def test_raw_binary(self):
        # A one-symbol identity rewrite. Every fifth-rule bit is expanded.
        g = Compiler(("A",), lambda q, a: Entry(True, q, (a,), False, False))
        n = g.tape(("A",))
        self.assertEqual(g.length[g.program], 2485)
        self.assertEqual(n, 5)
        payload = "".join(str(g.binary(g.program, i)) for i in range(5 * g.length[g.program]))
        rules = ("10000", "10", "10000", "0", payload)
        w = deque("00001")
        t = phase = 0
        m = Machine(g, g.program)
        for _ in range(2 * g.period):
            for _ in range(len(w)):
                if w.popleft() == "1":
                    w.extend(rules[t % 5])
                t += 1
            phase, n = m.sweep(phase, n)
            self.assertEqual(phase, (t + len(w)) % 5)
            self.assertEqual([g.digit(n, i) for i in range(g.length[n])],
                             [(t + i) % 5 for i, b in enumerate(w) if b == "1"])
        self.assertEqual((phase, n), (0, 5))

    def test_two_branches(self):
        p = (("decX", 0, 0),)
        g = compile_two(p)
        self.assertEqual(5 * g.length[g.program], 111029970941542893786805)
        result = list(replay(g, p, 0, 1, 0, 5))
        # A successful decrement followed by a real zero test.
        self.assertEqual(result[1], (1, 2455635376994697188519595, 45645528508))
        self.assertEqual(result[3], (3, 7221050159345151915854300, 45645525101))
        self.assertEqual(result[-1], (5, 12678099714877905195740610, 45645525101))

    def test_actual_empty_date(self):
        p = (("halt",),)
        g = compile_two(p)
        n = g.tape(encode(0, 1, 0))
        self.assertEqual(uncut(g, n, g.period), (236396113912072144605340, 0))


if __name__ == "__main__":
    unittest.main()
