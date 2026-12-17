import unittest
from itertools import product

from research.compass.overview import compass
from research.double_tape.overview import double_tape as tape
from research.general.orbits.orbits import sample


class DoubleTape(unittest.TestCase):
    def test_literal(self):
        o = tape.dock(2)
        for a, b in product(range(3), repeat=2):
            row = tape.board(a, b, spacing=2)
            end = o+1684+1818*b
            self.assertEqual({j for j in range(-250, end+251)
                              if row[j] != compass.stock(j)},
                             {200+202*a, o-1, end})

    def test_transfer(self):
        for a, b in [(0, 0), (0, 2), (1, 0), (2, 5)]:
            records = tape.replay(a, b, spacing=4)
            self.assertEqual([(r.tick, r.a, r.b, r.flag_a, r.flag_b, r.write)
                              for r in records],
                             [(2020*i, a+i, b-i, int(a+i != 0), int(i < b), int(i == b))
                              for i in range(b+1)])

    def test_stored_operands(self):
        for p, r in product(range(2), repeat=2):
            got = tape.replay(1, 3, data=(p, r))
            self.assertEqual([s.operands for s in got], [(p, r)]*4)
            self.assertEqual([s.result for s in got], [(p ^ r, r)]*3+[(p, r)])

    def test_accumulator(self):
        for p, saved in product(range(2), repeat=2):
            rows = tape.replay(0, 4, accumulator=(p, saved))
            self.assertEqual([r.saved for r in rows], [saved ^ (i % 2) for i in range(5)])
            self.assertEqual([r.delayed for r in rows],
                             [saved ^ (i % 2) ^ p ^ int(i == 4) for i in range(5)])
        reset = tape.replay(0, 4, accumulator=(1, 0), edit=(1, "right", 0))
        self.assertEqual([(r.saved, r.write, r.delayed) for r in reset], [(0, 0, 1), (1, 1, 1)])

    def test_binary(self):
        bank = tape.taps(0, 3)
        self.assertEqual(bank.rays, (228, 223, 221))
        got = tape.memory(0, 10, 3)
        self.assertEqual([m for _, m in got], [i % 8 for i in range(11)])
        self.assertEqual(len({bits for bits, _ in got}), 8)
        self.assertEqual(got[:3], got[8:])
        for i, (bits, _) in enumerate(got):
            for k in range(3):
                if i+(1 << k) < len(got):
                    self.assertNotEqual(bits[k], got[i+(1 << k)][0][k])
        self.assertEqual(tape.memory(1, 0, 0), [((), 0)])

    def test_stream(self):
        o = tape.dock(2)
        row = tape.stream(1, spacing=2, accumulator=(1, 1))
        twin = tape.board(1, 2, spacing=2, accumulator=(1, 1))
        self.assertEqual({j for j in range(-110, o+6000) if row[j] != twin[j]},
                         {o+1684+2*1818})
        windows = [(0, o-15, 15), (2100, o+2100-15, 15),
                   (4040, o+4040-15, 15), (5909, o+5909-15, 15)]
        self.assertEqual(sample(row, windows, "python"), sample(twin, windows, "python"))
        self.assertEqual(sample(row, [(2020*4, o+2020*4-5, 4)], "python")[1], ["1010"])

    def test_persistent_increment(self):
        before = tape.memory(0, 5, 2)
        after = tape.memory(0, 5, 2, increment=3)
        self.assertEqual(before[:3], after[:3])
        self.assertEqual([val for _, val in after], [0, 1, 2, 1, 2, 3])
        for (old, _), (new, _) in zip(before[3:], after[3:]):
            self.assertEqual(new, (old[0], 1-old[1]))

    def test_independent_decrements(self):
        for b, c, width in [(3, 0, 0), (0, 2, 2), (2, 3, 2), (3, 3, 2), (5, 3, 2)]:
            reads = tape.decrement(1, b, c, width, saved=1)
            self.assertEqual([(r.a, r.b, r.c, r.binary) for r in reads],
                             [(1+i, b-i, c-i, c-i) for i in range(min(b, c)+1)])
            for i, row in enumerate(reads):
                self.assertEqual((row.zero_b, row.zero_c), (int(i == b), int(i == c)))
                self.assertEqual((row.saved, row.write), (1 ^ (i % 2), 1 ^ (i % 2) ^ int(i == c)))

    def test_zero_gate_on_lower_command(self):
        w = 9*4+9
        q = tape.lower(w, 2)
        x = tape.triple(0, 2, 1, 2, spacing=w)
        windows = [(0, q-5, 1), (1871, q+1870, 1), (1873, q+1868, 1),
                   (2020, q+2020-5, 1), (3891, q+2020+1870, 1),
                   (3893, q+2020+1868, 1)]
        self.assertEqual(sample(x, windows, "python")[1], ["0", "0", "0", "1", "1", "0"])
        self.assertEqual(sample(x, windows[:3], "python", flip=(0, q+1684))[1],
                         ["0", "1", "1"])

    def test_intervention(self):
        left = tape.replay(2, 3, edit=(1, "left", 0))
        self.assertEqual([(r.a, r.b) for r in left], [(2, 3), (0, 2), (1, 1), (2, 0)])
        right = tape.replay(2, 5, edit=(1, "right", 2))
        self.assertEqual([(r.a, r.b) for r in right], [(2, 5), (3, 2), (4, 1), (5, 0)])
        cut = tape.replay(1, 3, data=(1, 1), edit=(1, "right", 0))
        self.assertEqual([r.result for r in cut], [(0, 1), (1, 1)])

    def test_independent_cone(self):
        o = tape.dock(2)
        x = tape.board(0, 2, spacing=2, data=(0, 1))
        windows = []
        for i in range(3):
            t, j = 2020*i, o+2020*i
            windows.extend([(t, 200, 1), (t, j-3, 2), (t, j+1684, 1),
                            (t+1870, j+1867, 6), (t+1871, j+1870, 1),
                            (t+1872, j+1869, 2)])
        self.assertEqual(sample(x, windows, "python")[1],
                         ["0", "00", "1", "011011", "0", "11",
                          "1", "00", "1", "011011", "0", "11",
                          "1", "00", "0", "011001", "1", "01"])
        self.assertEqual(sample(x, windows[9:12], "python",
                                flip=(2020, o+2020+1684))[1], ["011001", "1", "01"])

    def test_reversal(self):
        for a, b in [(0, 0), (0, 1), (1, 0), (1, 2), (2, 1)]:
            got = tape.sweep(a, b)
            out = [("out", 7380*i, a-i, b+i, int(i == a)) for i in range(a+1)]
            back = [("back", 7380*a+820+2020*i, i, a+b-i, int(i == a+b))
                    for i in range(a+b+1)]
            self.assertEqual([(r.stage, r.tick, r.a, r.b, r.write) for r in got], out+back)

    def test_invalid(self):
        for opts in (dict(spacing=0), dict(edit=(0, "left", 1)), dict(edit=(1, "right", 1)),
                     dict(edit=(3, "left", 0)), dict(data=(2, 1))):
            with self.assertRaises(ValueError):
                tape.replay(1, 2, **opts)
        with self.assertRaises(ValueError):
            tape.sweep(-1, 2)
        with self.assertRaises(ValueError):
            tape.decrement(0, 1, 4, 2)
        with self.assertRaises(ValueError):
            tape.memory(0, 0, 0, increment=0)


if __name__ == "__main__":
    unittest.main()
