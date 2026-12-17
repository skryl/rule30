"""Finite checks, separate from the unbounded Lean theorems."""
import unittest

from research.compass_bell.crest import compass_bell_crest as crest
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class CrestTest(unittest.TestCase):
    def test_launch_quotient(self):
        p = crest.TRI
        for j in range(6):
            for word in words(4):
                q = 1+crest.body(p, j, word)
                if not word:
                    self.assertEqual(q, 1)
                    continue
                color = crest.shade(p, j, word[0])
                self.assertEqual(q % 26, 13-2*color)
                unit = crest.size(j+1)
                t = crest.date(p, j, word)
                pop = crest.date(p, j+1, word[1:])-t
                self.assertEqual(pop % unit, 0)
                self.assertIn(pop//unit, range(13, 56, 2))
                self.assertLess(pop, 64*unit)
                roof = 13*crest.size(j+len(word))
                self.assertLess(roof, 2*t)
                self.assertLessEqual(t, roof)
                self.assertEqual(t == roof, p.armed(j) and word == "1")

    def test_append_turns(self):
        p = crest.TRI
        for j in range(6):
            for word in words(4):
                end = j+len(word)
                for v in words(3):
                    shift = crest.date(p, j, word+v)-crest.date(p, j, word)
                    if word:
                        turns = crest.turns(p, end, v)
                        self.assertEqual(shift, turns*13*crest.size(end))
                        self.assertLess(turns, 64**(len(v)+1))
                    else:
                        self.assertEqual(shift, crest.body(p, j, v)*crest.size(j+1))

    def test_unlabelled_pair(self):
        for suffix in range(1 << 11):
            x = suffix | (1 << 11)
            rows = []
            for _ in range(7):
                rows.append(x)
                x ^= x >> 1 | x >> 2
            for gap in range(1, 12):
                self.assertEqual(crest.pair(rows, gap, 11), suffix < (1 << (11-gap)))

    def test_periodic_strip(self):
        cfg = crest.layout()
        self.assertEqual(cfg.gaps, {1: 10, 2: 26, 3: 38})
        windows = [(t, t+crest.LOW, crest.WIDTH) for t in range(1301)]
        _, strips = sample(cfg.board.seed, windows, "python")
        self.assertEqual(list(crest.columns(crest.bits(cfg.board.seed), len(strips))),
                         [int(row[::-1], 2) for row in strips])

    def test_generated_and_silent(self):
        high, low = crest.replay(True), crest.replay(False)
        self.assertEqual(high.openings, ((5120, 0, 1, 1), (1690624, 1, 2, 1)))
        self.assertEqual(low.openings, ((550912, 0, 2, 1),))
        self.assertEqual((high.first_shallow, low.first_shallow), (13312, 851968))
        self.assertEqual((high.first_fixed, low.first_fixed), (1690624, 851968))
        self.assertEqual((len(high.matches), len(low.matches)), (14, 2))
        self.assertEqual(high.alarms, ((1690624, 1690637, 1690597),))
        self.assertEqual(low.alarms, ())

    def test_invalid(self):
        with self.assertRaises(ValueError):
            crest.body(crest.TRI, 0, "012")
        with self.assertRaises(ValueError):
            crest.replay(False, verify=True, extended=True)


if __name__ == "__main__":
    unittest.main()
