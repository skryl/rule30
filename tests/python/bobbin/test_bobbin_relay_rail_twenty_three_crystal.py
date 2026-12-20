import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_crystal import (
    ENTRY, LEAD, PERIOD, STOCK, arrival, background, board, load, observe, probe,
)
from research.general.orbits.orbits import sample


class TestCrystal(unittest.TestCase):
    def test_initial_stock(self):
        self.assertEqual((len(ENTRY), len(STOCK), len(LEAD)), (717, 656, 444))
        builder = _Compiler()
        builder.append(0, 0, LEAD[::-1])
        initial = builder.planes
        builder.append(int(STOCK[::-1], 2), 656, "")
        self.assertEqual(builder.planes, initial)
        self.assertEqual(f"{builder.word:0656b}"[::-1], PERIOD)
        self.assertEqual(load(2029), ENTRY+PERIOD*2)
        for n in (0, 1, 716, 718, 14000):
            self.assertEqual(load(n), (ENTRY+PERIOD*24)[:n])

    def test_common_exteriors(self):
        base = background()
        for i in (0, 1, 7, 21):
            for b in (False, True):
                row = board(i, b)
                last = 177+370+56*(4*i+b)
                self.assertEqual(row.start+len(row.data)-1, last)
                self.assertEqual(row.left, base.left)
                for z in (*range(-550, 178), *range(last+1, last+51)):
                    self.assertEqual(row[z], base[z])

    def test_stationary(self):
        self.assertEqual(observe(background(), 24)[1], "1"*24)
        for m in (0, 1, 2, 6):
            self.assertEqual(probe(m), arrival(12*m, 7*m))
            self.assertEqual(observe(board(7*m), m+1)[1], "1"*m+"0")
            self.assertEqual(observe(board(7*m, False), m+1)[1], "1"*(m+1))

    def test_moving_station(self):
        for i in (0, 1, 3, 10):
            for bit in (False, True):
                expected = {}
                for stage in (0, 1, 3, 15, 30):
                    for j in range(i+1):
                        expected[arrival(stage, j)] = str(int(j < i or not bit))
                    t, site, _ = arrival(stage, i)
                    expected[t+(not bit), site+(not bit), 1] = "0"
                samples = sorted(expected)
                _, raw = sample(board(i, bit), samples)
                self.assertEqual(raw, [expected[x] for x in samples])


if __name__ == "__main__":
    unittest.main()
