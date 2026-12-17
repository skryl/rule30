import unittest

from research.compass_queue.flare_duplex.compass_queue_flare_duplex import BEAT, PROGRAM, SITES, install, replay, stamp
from research.general.orbits.orbits import sample


class Duplex(unittest.TestCase):
    def test_independence(self):
        for w in ("0101", "0111", "1101", "1111"):
            x = install(w)
            self.assertEqual((x.start, len(x.data), len(x.left), len(x.right)), (20, 29, 143, 143))
            for i, site in ((0, 20), (2, 48)):
                y = install(w[:i]+str(1-int(w[i]))+w[i+1:])
                self.assertEqual([j for j in range(-200, 300) if x[j] != y[j]], [site])

    def test_scans(self):
        self.assertEqual(set(SITES), {25, 41})
        self.assertTrue(all(stamp(t+1) > stamp(t) for t in range(128)))
        for w in ("0101", "0111"):
            x = replay(w)
            self.assertEqual((x.empty, x.loss, x.queues), (9, 50, (w, "0")))
        y = replay("1101")
        self.assertEqual((y.empty, y.loss), (17, 94))
        self.assertEqual(y.heads, "11011011011101100")
        self.assertEqual(y.queues, ("1101", "0111", "0"))
        self.assertEqual(replay("1101", backend="python"), y)
        z = replay("1111", rounds=50)
        self.assertEqual((z.loss, z.empty), (None, None))
        self.assertEqual(z.column, BEAT*200)
        self.assertEqual(z.heads, "11111001"*50)

    def test_actual_writes(self):
        for w in ("0101", "0111", "1101", "1111"):
            y = replay(w)
            writes = ""
            for j, (phase, tape) in enumerate(PROGRAM.states(w, 31)):
                if not tape:
                    break
                if not phase and j:
                    self.assertEqual(writes[j-4:], y.queues[j//8])
                if tape[0] == "1":
                    writes += PROGRAM.rules[phase]

    def test_counterfactual(self):
        windows = [(5, 8, 52)]+[(t, -70, 170) for t in (6, 16, 49, 94)]
        for w in ("0101", "0111", "1101", "1111"):
            other = str(1-int(w[0]))+w[1:]
            x = replay(w, edit_round=0)
            y = replay(other)
            self.assertEqual((x.loss, x.queues, x.heads, x.column),
                             (y.loss, y.queues, y.heads, y.column))
            a = sample(install(w), windows, flip=x.edit)[1]
            b = sample(install(other), windows)[1]
            self.assertEqual([j for j, (u, v) in enumerate(zip(a[0], b[0]), 8) if u != v], [25])
            self.assertEqual(a[1:], b[1:])

    def test_delayed(self):
        x = replay("1111", rounds=43, edit_round=39)
        self.assertEqual((x.edit, x.empty, x.loss), ((1721, 25), 321, 1766))
        self.assertEqual(x.queues, ("1111",)*39+("0111", "0"))
        self.assertEqual(x.column, BEAT*(4*39)+replay("0111").column)

    def test_validation(self):
        for w in ("", "011", "0000", "11011"):
            with self.assertRaises(ValueError):
                install(w)
        with self.assertRaises(ValueError):
            replay("1101", edit_round=1)
        with self.assertRaises(ValueError):
            replay("1111", rounds=3, edit_round=2)


if __name__ == "__main__":
    unittest.main()
