import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.penta_toll_swift.bell.penta_toll_swift_bell import (
    channels, distance, orbit, read, replay, scatter, seed,
)


class BellTests(unittest.TestCase):
    def test_installation(self):
        for n, a, b in product((0, 4, 17), range(2), range(2)):
            d = distance(n)
            x = seed(n, a, b)
            for i in range(-100, d+100):
                expected = a if i == d+3 else b if i == d+5 else int(i % 8 < 3)
                self.assertEqual(x[i], expected)

    def test_full_cone(self):
        for a, b, flip in product(range(2), repeat=3):
            x = seed(0, a, b)
            gate, rows = orbit(0, a, b, 80, flip)
            req = [(10, 22, 1)]+[(t, -9, 10) for t in range(10, 81)]
            raw = sample(x, req, "python", flip=(10, 22) if flip else None)[1]
            self.assertEqual(int(raw[0]), gate)
            for t, data in enumerate(raw[1:], 10):
                cells = "".join(str(read(rows[t], t, i+t-24)) for i in range(-9, 1))
                self.assertEqual(data, cells)

    def test_all_branches(self):
        cases = {(0, 0): (None, 8), (0, 1): (8, 16), (1, 0): (16, 8), (1, 1): (16, 8)}
        for n, case, flip in product((0, 1, 33), cases, range(2)):
            d = distance(n)
            result = replay(n, *case, through=1300, flip=flip)
            first = cases[case][flip]
            if first is None:
                self.assertEqual(result.reports, ())
                self.assertEqual(result.clocks, ())
                continue
            first += d
            self.assertEqual(result.reports[0], first)
            for t in range(first, (1300+first)//2+1):
                self.assertTrue(any(t <= u <= 2*t-first for u in result.reports))
            self.assertEqual([w.period for w in result.clocks[:3]], [5, 10, 20])
            for old, new in zip(result.clocks[:2], result.clocks[1:3]):
                steps, word = scatter(old.data)
                self.assertEqual(new.ray-old.ray, steps+1)
                self.assertEqual(new.start-old.start, steps*old.period)
                self.assertEqual(word.count("1") % 2, 1)

    def test_contact_cone(self):
        result = replay(0, 0, 1)
        self.assertEqual([c.ray for c in result.clocks], [8, 83, 106])
        self.assertEqual([c.tick for c in result.contacts], [385, 610])
        self.assertEqual([c.arrival for c in result.contacts], [654, 1081])
        self.assertEqual(result.contacts[0].original, (0, 1))
        self.assertEqual(result.contacts[0].changed, (0, 0))
        self.assertEqual(result.contacts[1].original, (1, 1))
        self.assertEqual(result.contacts[1].changed, (1, 0))
        for c in result.contacts:
            self.assertTrue(c.tick <= c.next_report <= c.tick-c.site)
            for change, expected in ((None, c.original), ((c.tick, c.site), c.changed)):
                req = [(c.arrival, -9, 10)]
                bits = sample(seed(0, 0, 1), req, "python", flip=change)[1][0]
                measured = (int(bits[9] != bits[1]), int(bits[8] != bits[0]))
                self.assertEqual(measured, expected)

    def test_shift_control(self):
        _, rows = orbit(0, 0, 0, 160)
        self.assertTrue(all(channels(x, t, 24) == (0, 0) for t, x in enumerate(rows)))
        self.assertTrue(any(channels(x, t, 24, gap=7) != (0, 0) for t, x in enumerate(rows)))

    def test_long_circular_word(self):
        clock = replay(0, 0, 1).clocks[2]
        steps, out = scatter(clock.data)
        self.assertEqual((steps, out), (842348, "00010100101100010100"))
        self.assertEqual((clock.ray+steps+1, clock.start+20*steps), (842455, 16847560))

    def test_invalid(self):
        for f in (lambda: distance(-1), lambda: seed(0, 0, 2), lambda: orbit(0, 0, 0, 10),
                  lambda: replay(10, 0, 0, 70), lambda: scatter(""), lambda: scatter("x")):
            with self.assertRaises(ValueError):
                f()


if __name__ == "__main__":
    unittest.main()
