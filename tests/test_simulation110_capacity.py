import unittest
from itertools import product

from research.double_relay.reel_four import double_relay_reel_four as ring
from research.double_relay.reel_three import double_relay_reel_three as strip
from research.general.packets.relay import evolve
from research.general.simulation110_capacity.simulation110_capacity import histories, minimum_reserved


def next110(word, wrap):
    x = (word[-1] if wrap else "0") + word + (word[0] if wrap else "0")
    return "".join(str((110 >> int(x[i:i+3], 2)) & 1) for i in range(len(word)))


class HistoryTests(unittest.TestCase):
    def test_explicit_collision(self):
        for word in ("01011", "01101"):
            self.assertEqual(next110("0"+word+"0", False), "0111110")

    def test_independent_enumeration(self):
        for n in range(1, 12):
            words = ["".join(xs) for xs in product("01", repeat=n)]
            for mode in ("strip", "line", "ring"):
                found = sum(next110(word, mode == "ring") == "1"*n
                            for word in words if mode != "line" or word[0] == "1")
                self.assertEqual(histories(n, mode), found, (mode, n))

    def test_tiling_formula(self):
        counts = [1, 0, 1]
        for n in range(3, 260):
            counts.append(counts[n-2]+counts[n-3])
        for n in range(3, 257):
            self.assertEqual(histories(n, "line"), counts[n+1])
            self.assertEqual(histories(n, "strip"), counts[n+3])
            self.assertEqual(histories(n, "ring"), 2*counts[n]+counts[n-3])

    def test_thresholds(self):
        for n, mode, t, d, count in ((20, "ring", 5, -3, 277),
                                     (25, "strip", 6, -4, 1081),
                                     (27, "line", 6, -4, 1081)):
            self.assertEqual(histories(n, mode), count)
            self.assertEqual(minimum_reserved(n-1, mode, t, d), 0)
            self.assertEqual(minimum_reserved(n, mode, t, d), 1)
        self.assertEqual(minimum_reserved(20, "ring", 5, 5), 9)
        self.assertEqual(minimum_reserved(20, "ring", 5, 7), 7)
        for args in ((0, "ring", 5, 1), (5, "other", 5, 1), (1, "line", -1, 0)):
            with self.assertRaises(ValueError):
                minimum_reserved(*args)

    def test_physical_history(self):
        # In the existing codes every collision retains different bits in
        # the exposed interval just east of the canonical returned code.
        for machine, n, width, t, d in ((ring, 4, 16, 5, -3), (strip, 3, 11, 6, -4)):
            for tail in ("0", "1", "01101"):
                seen = set()
                for word in map("".join, product("01", repeat=n)):
                    row = machine.start(word, tail)
                    patch = sum(row[x] << (x-d+t) for x in range(d-t, width+2*t))
                    result = evolve(patch, t)
                    code = result & ((1 << width) - 1)
                    exposed = (result >> width) & ((1 << (t-d)) - 1)
                    self.assertEqual(code, machine.code(next110(word, machine == ring)))
                    self.assertNotIn((code, exposed), seen)
                    seen.add((code, exposed))


if __name__ == "__main__":
    unittest.main()
