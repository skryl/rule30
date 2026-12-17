"""Two generated writes and indefinitely distinguishable histories."""
import itertools
import unittest

from research.general.lamp_cross import cross_ranks, lamp_cross as cross


class TestCross(unittest.TestCase):
    def test_rank(self):
        self.assertEqual(cross_ranks.verify(cross_ranks.stored()), 10951)

    def test_all_entries(self):
        self.assertEqual(len(cross.TABLE), 3072)
        self.assertEqual(sum(z is not None for z in cross.TABLE.values()), 648)
        for x in range(8192):
            if not cross.ready(x):
                continue
            y = "10000000" + f"{x:013b}"[::-1]
            expected = cross.indicator(x)
            self.assertEqual(cross.visible(y), expected)
            self.assertEqual(cross.visible(y[:9]+str(1-int(y[9]))+y[10:]), expected)
            self.assertIsNone(cross.visible("0"+y[1:]))
            self.assertIsNone(cross.visible(y[:2]+"1"+y[3:]))

    def test_untouched_orbit(self):
        terminal, data = cross.replay(3, (0,)*4, "python")
        self.assertEqual(terminal.bit_length(), 2242)
        self.assertEqual([r.turn.start+560*i for i, r in enumerate(data)],
                         [8, 600, 1152, 1704])
        self.assertEqual([r.turn.arrival+560*i for i, r in enumerate(data)],
                         [12, 606, 1154, 1706])
        self.assertEqual([r.low for r in data], [1, 0, 1, 1])
        self.assertEqual(cross.history(terminal, 2), data[2:])
        self.assertEqual(cross.history(terminal, 1), data[3:])

    def test_four_physical_comparisons(self):
        self.assertEqual(cross.compare(3, "python"), ((1, 25), (0, 17), (0, 17), (1, 25)))
        for word in (0, 23, 31, (1 << 171)+7):
            q = cross.first(word).alarm
            self.assertEqual(cross.compare(word, "python"),
                             tuple((q ^ a ^ b, 17+8*(q ^ a ^ b))
                                   for a, b in itertools.product((0, 1), repeat=2)))

    def test_snapshot_without_seed(self):
        bits = (1, 0, 1, 1)
        for word in (3, 0, 31, (1 << 200)+3):
            terminal, data = cross.replay(word, bits, "python")
            decoded = cross.history(terminal, 4)
            self.assertEqual(decoded, data)
            self.assertEqual(decoded[0].previous, word)
            self.assertEqual(tuple(r.switch for r in decoded), bits)
            self.assertEqual(tuple(r.low for r in decoded), tuple(r.turn.alarm ^ r.switch
                                                                    for r in decoded))

    def test_capacity_and_timing(self):
        records = {}
        for s in itertools.product((0, 1), repeat=4):
            word = 3
            for bit in s:
                word = cross.run_block(word, bit)
            records[s] = word
        self.assertEqual(len({w >> 32 for w in records.values()}), 16)
        self.assertEqual(len({w >> (5+560*4) for w in records.values()}), 1)
        for a, b in itertools.combinations(records, 2):
            j = cross.distinguish(3, a, b)
            self.assertEqual((records[a] ^ records[b]).bit_length(), j)
            self.assertGreaterEqual(j, 33)
            self.assertLessEqual(j, 5+560*4)
            self.assertEqual((cross.advance(records[a], 0, 42) ^
                              cross.advance(records[b], 0, 42)).bit_length(), j+42)
        x = cross.read(cross.run_block(cross.run_block(3, 0), 0))
        y = cross.read(cross.run_block(cross.run_block(3, 1), 0))
        self.assertNotEqual(x.turn.start, y.turn.start)

    def test_binary_inverse(self):
        for x in range(2048):
            self.assertEqual(cross.invert(cross.east(x)), x)
        for n in (127, 512, 2048):
            x = (1 << n)-1
            self.assertEqual(cross.invert(cross.east(x)), x)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            cross.first(1)
        with self.assertRaises(ValueError):
            cross.replay(3, (1, 2))
        with self.assertRaises(ValueError):
            cross.distinguish(3, (0,), (0,))


if __name__ == "__main__":
    unittest.main()
