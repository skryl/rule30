import ast
import itertools
import unittest
from pathlib import Path

from prize_automata import center_trace, certificate, minimize, signature


class PrizeAutomata(unittest.TestCase):
    def test_single_seed(self):
        # A direct local update on a growing row, independent of bit packing.
        row = [1]
        self.assertEqual(center_trace(0), b"")
        for t, bit in enumerate(center_trace(257)):
            self.assertEqual(row[t], bit)
            padded = [0, 0, *row, 0, 0]
            row = [a ^ (b | c) for a, b, c in zip(padded, padded[1:], padded[2:])]

    def test_small_minima(self):
        # Enumerate all machines with at most three states. Renumber the
        # initial state to zero. Any eight-bit trace outside this set
        # needs at least four states, and replay supplies the upper bound.
        sizes = {}
        for n in (1, 2, 3):
            for edges in itertools.product(range(n), repeat=2*n):
                states = [edges[0], edges[1]]
                for t in range(2, 8):
                    states.append(edges[2*states[t//2] + t%2])
                for out in itertools.product((0, 1), repeat=n):
                    sizes.setdefault(bytes(out[q] for q in states), n)
        for bits in itertools.product((0, 1), repeat=8):
            trace = bytes(bits)
            m = minimize(trace)
            self.assertEqual(len(m.output), sizes.get(trace, 4))
            self.assertEqual(bytes(map(m.predict, range(8))), trace)

    def test_center_minima(self):
        trace = center_trace(4096)
        for k, size in enumerate((1, 2, 3, 5, 10, 15, 31, 54, 91, 161, 266, 513), 1):
            with self.subTest(width=k):
                m = minimize(trace[:1 << k])
                self.assertEqual(len(m.output), size)
                self.assertEqual(bytes(map(m.predict, range(1 << k))), trace[:1 << k])
                self.assertEqual(m.initial == len(m.witnesses), k in (7, 12))

    def test_lean_certificate(self):
        trace = center_trace(4096)
        prefixes = certificate(trace)
        path = Path(__file__).resolve().parents[1] / "Rule30" / "PrizeAutomata.lean"
        source = path.read_text()

        def literal(declaration):
            tail = source.split("private def " + declaration)[1]
            return ast.literal_eval(tail.split("]", 1)[0].strip() + "]")

        self.assertEqual(prefixes, literal("witnesses : List Nat :="))
        self.assertEqual(len(prefixes), 512)
        responses = [signature(trace, p, 3) for p in prefixes]
        for a, b in zip(responses, responses[1:]):
            self.assertLess(a, b)
            self.assertFalse(b.startswith(a))
        m = minimize(trace)
        width, table, outputs = m.packed()
        self.assertEqual((m.initial, width), (512, 10))
        for name, expected in (("table", table), ("outputBits", outputs)):
            chunks = literal(name + " : Nat := joinChunks")
            self.assertEqual(expected, sum(x << (320*i) for i, x in enumerate(chunks)))

    def test_census_and_matching_machine(self):
        # Independently count the response lists in PrizeCensus.lean.
        # A longer list also covers its truncation at suffix length three.
        trace = center_trace(32768)

        def levels(p, depth):
            return tuple(trace[p << d:(p+1) << d] for d in range(depth+1))

        early = {levels(p, 4) for p in range(1, 2048)}
        covered = {word[:4] for word in early}
        late = {levels(p, 3) for p in range(2048, 4096)}
        self.assertEqual((len(early), len(covered), len(late - covered)),
                         (2047, 1990, 1872))
        machine = minimize(trace)
        self.assertEqual(len(machine.output), len(early) + len(late - covered))
        self.assertEqual(bytes(map(machine.predict, range(len(trace)))), trace)

    def test_input_constraints(self):
        for trace in (b"", b"\x01", bytes(3), bytes([0, 2])):
            with self.assertRaises(ValueError):
                minimize(trace)
        with self.assertRaises(ValueError):
            minimize(bytes([0, 1])).predict(-1)
        with self.assertRaises(ValueError):
            certificate(center_trace(256))
