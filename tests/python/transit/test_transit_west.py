import unittest
from itertools import combinations, product

from research.transit.instruction.transit_instruction import ROOT
from research.transit.sense.transit_sense import source
from research.transit.west.transit_west import (FINISH, GATES, PUT, chamber, check, compile_probe, compute,
                          delayed, digits, first, operate, period, program, pulses, replay, wall)


class WestTest(unittest.TestCase):
    def test_pulse_tables(self):
        for u, b in product(range(2), repeat=2):
            pair = operate(b << 14, PUT[u])
            self.assertEqual(pair, (1 if u else 4) + (b << 14))
            for g, code in enumerate(GATES):
                self.assertEqual(len(code), 14)
                self.assertEqual(operate(pair, code), compute(((u, g),), b) << 14)
        for s, b in product(range(4), range(2)):
            surrounding = int(digits(wall(s, 1, 14))[::-1], 2)
            self.assertEqual(operate(b << 14, FINISH[s]), surrounding + (b << 14))

    def test_all_phase_pairs(self):
        for n in range(6):
            src = source(n)
            for x, y in combinations(src.phases, 2):
                t, _, _ = first(x, y, len(src.phases))
                self.assertLess(t, 1 << n)

    def test_both_visible_branches(self):
        src = source(4)
        cases = set()
        for i, j in combinations(range(32), 2):
            x, y = src.phases[i], src.phases[j]
            t, far, inv = first(x, y, 32)
            key = (far, inv, t % 4)
            if key not in cases:
                p = compile_probe(x, y, 32)
                for bit, z in enumerate((x, y)):
                    replay(p, z, bit, "python")
                cases.add(key)
        self.assertEqual(len(cases), 16)
        with self.assertRaises(ValueError):
            first(9, 9, 20)

    def test_capture_and_program(self):
        src = source(6)
        x, y = src.phases[50], src.phases[112]
        self.assertEqual((x ^ y) & 2047, 0)
        p = compile_probe(x, y, 128, ((0, 14), (1, 7), (0, 6)))
        self.assertEqual(p.start, 16)
        self.assertEqual(p.time, 87)
        for bit, z in enumerate((x, y)):
            replay(p, z, bit, "python")

    def test_aligned_delay(self):
        w = ((1, 7),)
        device = chamber(w, 16)
        self.assertEqual(device, "00001100001001100000000000000001")
        self.assertEqual(period(device), 2048)
        for b in (0, 1):
            delayed(w, 2048, b, "python", "110110011")
        with self.assertRaises(RuntimeError):
            delayed(w, 2049, 1, "python")

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native_all_gates(self):
        for u, b, g in product(range(2), range(2), range(16)):
            w = ((u, g),)
            prefix = digits(program(0, pulses(w, 0), 96))
            seed = prefix + "0"*14 + str(b) + "10101011"
            out = compute(w, b)
            queries = [(0, 96, 15, b << 14), (2, 92, 15, (1 if u else 4) + (b << 14)),
                       (16, 64, 15, out << 14)]
            queries.extend((t, 110-2*t, 1, out) for t in range(23, 55, 4))
            check(seed, queries, "auto")

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native_arrival_and_payload(self):
        for d, b in product((2048, 4096), range(2)):
            delayed(((1, 7),), d, b, "auto", "110110011")
        src = source(9)
        x, y = src.phases[256], src.phases[769]
        self.assertEqual((x ^ y) & ((1 << 23)-1), 0)
        p = compile_probe(x, y, 1024, ((1, 7),))
        self.assertEqual((p.start, p.far), (12, 1))
        for bit, z in enumerate((x, y)):
            replay(p, z, bit)


if __name__ == "__main__":
    unittest.main()
