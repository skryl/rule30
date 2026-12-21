from itertools import product
from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_script as script


class ForkInstructions(TestCase):
    def test_update(self):
        for g, u, c in product(range(16), range(2), range(2)):
            low, high = script.value(g, u, 0), script.value(g, u, 1)
            self.assertEqual((1-high) ^ ((low == high) | c), script.value(g, u, c))

    @skipUnless(script.EXE.is_file() and script.west.PRELOAD.is_file(),
                "build orbit_fast and preload_fast")
    def test_program(self):
        for u, c in product(range(2), repeat=2):
            _, start, end, out = script.run("x", {"x": c}, script.EXAMPLE, u)
            self.assertEqual(end-start, 168*len(out))
            for (g, h), (old, new, d, j) in zip(script.EXAMPLE, out, strict=True):
                self.assertEqual(old, c)
                c = script.value(g, u, c)
                self.assertEqual((new, d, j), (c, script.value(h, u, c), 115 if c else 121))

    @skipUnless(script.EXE.is_file() and script.west.PRELOAD.is_file(),
                "build orbit_fast and preload_fast")
    def test_empty(self):
        _, start, end, out = script.run("x", {"x": 1}, [], 0)
        self.assertEqual((start, out), (end, []))

    @skipUnless(script.EXE.is_file() and script.west.PRELOAD.is_file() and
                getenv("RULE30_PRIME_FORK") == "1", "set RULE30_PRIME_FORK=1 for a full program")
    def test_full(self):
        _, _, _, out = script.run("x", {"x": 1}, script.EXAMPLE, 1, full=True)
        self.assertEqual(out, [(1, 1, 0, 115), (1, 0, 1, 121), (0, 1, 1, 115), (1, 0, 0, 121)])
