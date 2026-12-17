from collections import Counter
import unittest

from research.transit.study_return.transit_return import (PLANES, ROOT, compile_return, controls, find, library, pack, replay,
                            representatives)
from research.transit.study_return.transit_return_bound import CATALOG, catalog, graph


class ReturnTest(unittest.TestCase):
    def test_signals(self):
        for (p, a, b), y in representatives(32):
            self.assertEqual(controls(p, y), (p, a, b))
            z = y
            for _ in range(p):
                z ^= (z >> 1) | (z >> 2)
            self.assertEqual(y, z)
        self.assertEqual(len(find(32)), 1297)

    def test_planes(self):
        self.assertEqual(len(set(library())), 4096)
        self.assertEqual(PLANES.read_text(), pack(library()))

    def test_short_returns(self):
        nodes, _ = graph(64)
        counts = Counter(t for t, _, _ in nodes)
        self.assertEqual(len(nodes), 2623)
        self.assertEqual([counts[1 << k] for k in range(6)], [2, 6, 10, 34, 66, 2114])
        self.assertEqual(CATALOG.read_text(), catalog())

    def test_register(self):
        register = (1, 4, 7, 2, 5, 0, 3, 6)
        code, program = compile_return((1, 0), 0, register)
        self.assertEqual((code, program), (0xa05, 0x4e50e))
        for initial in range(8):
            bits = initial
            row = (program << 4) | int(f"{initial:03b}"[::-1], 2)
            for k in range(1, 17):
                for _ in range(64):
                    row ^= (row >> 1) | (row >> 2)
                if not k % 2:
                    bits = register[bits]
                self.assertEqual(row >> 4, program)
                self.assertEqual(f"{row & 15:04b}"[::-1], f"{bits:03b}{k % 2}")
        with self.assertRaises(ValueError):
            compile_return((1, 2, 3, 0), 0, (1, 0))
        with self.assertRaises(ValueError):
            compile_return((1, 2, 3, 0), 0, register)

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_all_programs(self):
        self.assertIn(replay(library()), ("scalar", "avx2", "avx512"))
