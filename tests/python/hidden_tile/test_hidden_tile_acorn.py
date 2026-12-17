from itertools import product
import unittest

from research.hidden_tile.acorn.hidden_tile_acorn import CLOCK, ENTRIES, MARK, SECOND, STRIDE, gate, install, replay, two
from research.general.orbits.orbits import sample


class AcornTest(unittest.TestCase):
    def test_closure(self):
        start = {(x, (x >> 1) & 1) for x in ENTRIES}
        active = start
        total = 0
        for p in range(STRIDE):
            total += len(active)
            c, q = (CLOCK >> p) & 1, (SECOND >> p) & 1
            after = set()
            for z, e in active:
                self.assertEqual(c | (z & 1), c | q)
                d = (z >> 3) & 1
                self.assertEqual(not c and z % 8 == 7, p == 20 and not e and not d)
                nxt = (1 - e) | d if p == 20 else e
                for b in (0, 1):
                    x = z | (b << 10)
                    after.add((((c | (x << 1)) ^ (x | (x >> 1))) % 1024, nxt))
            active = after
        self.assertEqual(total, 2745)
        self.assertEqual(start, active)

    def test_inputs(self):
        for a, b in product(range(2), repeat=2):
            _, reg, data, hits = replay(gate(a, b), 1, "python")
            self.assertEqual((reg, data), (f"{a}{(1-a) | b}", str(b)))
            self.assertEqual(hits, [20] if not a and not b else [])
            _, reg, data, hits = replay(two(a, b), 2, "python")
            self.assertEqual((reg[:2], data), (f"1{a}", f"{a}{b}"))
            self.assertEqual(hits, [42] if not a and not b else [])

    def test_again(self):
        self.assertEqual(replay(two(0, 0), 80)[3], [42, 1252])
        self.assertEqual(replay(two(1, 0), 80)[3], [1450])
        data = sample(install(two(0, 0)), [(r, -1, 5) for r in range(43)],
                      "python", flip=(22, 1))[1]
        self.assertNotIn(MARK, [s[:4] for s in data])
        self.assertEqual(data[42][-1], "1")
