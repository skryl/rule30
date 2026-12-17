import itertools
import unittest

from research.forward_loom_bobbin.circuit.forward_loom_bobbin_circuit import (
    INPUTS, NAND, P, XOR, Y, act, choices, circuit, load, phase_path, replay,
    section, send, synthesize,
)


class CircuitTests(unittest.TestCase):
    def test_action(self):
        for n in range(4):
            for w in itertools.product(range(5), repeat=n):
                lifted = ''.join(map(str, w))
                for p in range(5):
                    self.assertEqual(tuple(map(int, section(lifted, p))), send(p, w).ones)

    def test_nand(self):
        suffix = synthesize(NAND)
        for x, y in INPUTS:
            word = load(choices(x, y, suffix))
            seen = replay(word, 3)
            self.assertEqual([r.phase for r in seen], [x, y, 1-x*y])
            self.assertTrue(all(r.head == '1' for r in seen))

    def test_xor(self):
        suffix = synthesize(XOR)
        baseline = choices(0, 0, suffix)
        for x, y in INPUTS:
            u = choices(x, y, suffix)
            self.assertEqual(len(u), len(baseline))
            diff = [i for i, (a, b) in enumerate(zip(u, baseline)) if a != b]
            self.assertEqual(diff, [11, 12]*y+[14, 15]*x)
            values = circuit(x, y, XOR)
            self.assertEqual(values[-1], x ^ y)
            path = phase_path(values)
            self.assertEqual(act(path[:-1], f'033{y}{2+x}'+suffix), path[1:])
            reports = replay(load(u), 6)
            self.assertEqual(tuple(r.phase for r in reports), values)
            self.assertEqual([r.appendant for r in reports], [Y if b else P for b in values])
            self.assertTrue(all(a.command < b.command for a, b in zip(reports, reports[1:])))

    def test_diagnostic(self):
        suffix = synthesize(XOR)
        for x, y in INPUTS:
            edited = replay(load(choices(x, y, suffix)), 6, swap=2)
            self.assertEqual(edited[2].appendant, P if not x*y else Y)
            self.assertEqual(edited[-1].head, '0')
