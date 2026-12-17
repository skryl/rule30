"""Independent literal replay of GridMemorySchedule."""

from itertools import combinations, product
from random import Random
import unittest

from research.general.grid_memory import grid_memory as gm
from research.general.grid_product import grid_product as gp
from research.general.grid_wire import grid_wire as g


def words(n):
    return map("".join, product("01", repeat=n))


class GridMemoryTest(unittest.TestCase):
    def test_assignment_at_one_gate(self):
        for p, pair, answers in product(words(3), combinations(words(2), 2), product(range(2), repeat=2)):
            x, z = pair
            y, u = gm.program(0, p, x, z, *answers)
            for w, answer in zip(pair, answers):
                self.assertEqual(gm.sample(p, w, y, u), answer)
                chain = list(gp.program(0, p, gm.mix(w, y, u)))
                self.assertEqual(chain[-1][0] + 3, 15)
                self.assertEqual(chain[-1][-1], answer)

    def test_longer_prefix_update(self):
        rng = Random(40)
        for k in (1, 2, 3):
            left = "".join(rng.choices("01", k=gm.width(k) - 4))
            x, z = left + "0000", left + "1011"
            for a, b in product(range(2), repeat=2):
                y, u = gm.program(k, "100", x, z, a, b)
                self.assertEqual(y[:-4], "0" * len(left))
                self.assertEqual(gm.sample("100", x, y, u), a)
                self.assertEqual(gm.sample("100", z, y, u), b)

    def test_keep_distinguishes_all_ten_bit_words(self):
        rows = gm.decisions()
        self.assertEqual(len(set(rows)), 1024)
        for x in (0, 11, 103, 288, 1023):
            for v in (1, 2, 140, 400, 691, 1023):
                tape = ["0"] * 23
                for i in range(10):
                    tape[2 * i + 1] = str(x >> i & 1)
                    tape[2 * i + 2 if i < 9 else 22] = str(v >> i & 1)
                start = g.packet(0, "110", "".join(tape))
                row = next(g.run(start, 30, -2, 4)).advance(30)
                self.assertEqual(rows[x] >> v & 1, gp.instruction(row).keep)

    def test_bad_requests(self):
        with self.assertRaises(ValueError):
            gm.program(0, "110", "00", "00", 0, 1)
        with self.assertRaises(ValueError):
            gm.mix("0", "00", 1)


if __name__ == "__main__":
    unittest.main()
