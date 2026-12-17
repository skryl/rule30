import unittest
from itertools import product
from random import Random

from research.double_tape.receiver.double_tape_receiver import background, contact, due, install, port, tap, watch
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


class ReceiverTests(unittest.TestCase):
    def test_remote_selector(self):
        for d, m in ((0, 0), (0, 1), (4, 3)):
            j = port(d+11*m)
            upper = Row("10111001", start=j+21, left="100", right="11100010")
            for a, b, c in product(range(2), repeat=3):
                x = install(upper, d, m, a, b, c)
                self.assertEqual(cone(x, j+19, j+88), cone(upper, j+19, j+88))
                self.assertEqual([x[j+i] for i in (5, 6, 7)], [a, b, c])
                flag = a if b else c
                copies = f"{flag}1{flag}"
                self.assertEqual(sample(x, [(11, j, 3)], "python")[1], [copies])
                t = due(d, 26*m)
                trace = watch(x, d, t+220)
                self.assertEqual(trace.first, t if flag else None)
                self.assertEqual(trace.samples[26*m+1][:3], copies)
                if m:
                    self.assertEqual(trace.raised, 26*m if flag else None)
                    self.assertEqual(trace.samples[:26*m],
                                     (background(d, port(d), 10),)*(26*m))

    def test_single_edit_and_late_press(self):
        d, m = 1, 2
        upper = Row("", right="1110101")
        x = install(upper, d, m, 1, 0, 0)
        y = install(upper, d, m, 1, 1, 0)
        j = port(d+11*m)+6
        self.assertEqual([i+x.start for i, pair in enumerate(zip(x.data, y.data))
                          if pair[0] != pair[1]], [j])
        through = due(d, 26*m)+220
        self.assertEqual(watch(x, d, through, flip=(0, j)), watch(y, d, through))
        k = 257
        self.assertIsNone(watch(x, d, due(d, k)+11).first)
        changed = watch(x, d, due(d, k)+11, flip=(11*k, tap(d)))
        self.assertEqual(changed.first, due(d, k))
        self.assertEqual(changed.samples[k+1][:3], "111")

    def test_no_upper_hypothesis(self):
        rng = Random(7103)
        observed = set()
        for d in range(4):
            for _ in range(12):
                high = port(d)+10
                u = Row(f"{rng.getrandbits(128):0128b}", start=high, right="01111010")
                x = contact(u, d)
                self.assertEqual(cone(x, high, high+150), cone(u, high, high+150))
                t = watch(x, d, 880)
                k = t.raised
                if k is None:
                    self.assertIsNone(t.first)
                    continue
                observed.add(k)
                self.assertEqual(t.samples[:k], (background(d, port(d), 10),)*k)
                if k+1 < len(t.samples):
                    self.assertEqual(t.samples[k+1][:3], "111")
                self.assertEqual(t.first, due(d, k) if due(d, k) <= 880 else None)
        self.assertGreater(len(observed), 2)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install(Row("1"), 0, 1, 1, 2, 0)
        with self.assertRaises(ValueError):
            contact(Row("0"), -1)


if __name__ == "__main__":
    unittest.main()
