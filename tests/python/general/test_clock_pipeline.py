"""Cross-check the compiler, the separate packed replay and intermediate edits."""

from itertools import product
import os
import random
from tempfile import TemporaryDirectory
import unittest

from research.general.clock_pipeline import clock_pipeline as pipe
from research.general.clock_selector.clock_selector import measure, step


def reference(layout, bit, edit):
    row = layout.row(bit)
    tokens, hits = [], []
    for t in range(layout.through+1):
        for i, (date, k) in enumerate(layout.tokens):
            if t == date:
                row ^= int(i == edit) << k
                tokens.append((row >> k) & 15)
        if row >> (layout.through-t) & 255 == 0x2a:
            hits.append(t)
        row = step(row)
    return tuple(tokens), tuple(hits)


class PipelineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = TemporaryDirectory()
        cls.exe = pipe.build(cls.tmp.name)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_signed_register(self):
        for s in (0, 1):
            for bits in product("01", repeat=4):
                data = "".join(bits)
                total = 0
                parity = 0
                for i, a in enumerate(bits):
                    parity ^= int(a)
                    total += parity << i
                for sign in ("+", "-"):
                    stage = pipe.instruction(["+0000"], [sign+data])
                    n = measure(stage.selected, s)[0] + measure(stage.fixed, 0)[0]
                    self.assertEqual(n-stage.bound, total*(1-2*s)*(1 if sign == "+" else -1))

    def test_prep(self):
        rng = random.Random(938)
        for n in (6, 7, 65, 456, 462, 913):
            word = rng.getrandbits(n)
            for drive in (pipe.checker(1), pipe.checker(2), pipe.PORTS):
                self.assertEqual(pipe.inverse(self.exe, word, n, drive, 73),
                                 pipe.inverse(None, word, n, drive, 73))

    def test_separate_engine(self):
        rng = random.Random(428)
        for n in (177, 452, 1063):
            a = pipe.Layout(rng.getrandbits(2*n+20), n,
                            ((0, 2*n+21), (n//3, 64), (n//2, 127)))
            for edit in (None, 1, 2):
                self.assertEqual(pipe.replay(self.exe, a, 0, edit), reference(a, 0, edit))

    def test_identity(self):
        a = pipe.prepare(self.exe, [], after=8)
        self.assertEqual(a, pipe.prepare(None, [], after=8))
        self.assertEqual(pipe.replay(self.exe, a, 0), ((8,), (312,)))
        self.assertEqual(pipe.replay(self.exe, a, 1), ((9,), ()))

    @unittest.skipUnless(os.getenv("CLOCK_PIPELINE_FULL"), "million-row pipeline replay")
    def test_chain(self):
        a = pipe.prepare(self.exe, pipe.example(), after=16)
        self.assertEqual(a.through, 1174504)
        self.assertEqual([(t, t+k-a.through-7) for t, k in a.tokens],
                         [(0, 535066), (21744, 528533), (43488, 522000)])
        self.assertEqual(a.row(0) ^ a.row(1), 1 << a.tokens[0][1])
        for bit, edit in product((0, 1), (None, 1)):
            z = bit ^ int(edit is not None)
            self.assertEqual(pipe.replay(self.exe, a, bit, edit),
                             ((8+bit, 8+z, 9-z), (1174488,) if z else ()))


if __name__ == "__main__":
    unittest.main()
