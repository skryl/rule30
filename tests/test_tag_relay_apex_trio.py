import os
import random
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.synth import tag_relay_apex_trio as t


def change(merge, a, b):
    return tuple(b if i == a else a if i == b and not merge else i for i in range(16))


class ApexTrio(unittest.TestCase):
    def test_cards(self):
        self.assertEqual(len(t.CARDS), 21)
        for card in t.CARDS:
            first, _, a, b = card
            self.assertEqual(t.table(t.body(card)), change(first == "D", a, b))
        for script in t.SCRIPTS.values():
            self.assertEqual(t.bridge.geometry(script)[1], t.PERIOD)

    def test_all_pairs(self):
        self.assertEqual(len(t.pointers()), 480)
        for m in (False, True):
            for a in range(16):
                for b in range(16):
                    w = t.slot(m, a, b)
                    self.assertEqual(len(w), 51)
                    self.assertEqual(w.count("D"), int(m and a != b))
                    self.assertEqual(t.table(w), change(m, a, b))

    def test_all_ranks(self):
        rng = random.Random(21016)
        for rank in range(1, 17):
            for _ in range(8):
                values = rng.sample(range(16), rank)
                outputs = values + rng.choices(values, k=16-rank)
                rng.shuffle(outputs)
                w = t.compile(outputs)
                self.assertEqual(w.count("D"), 16-rank)
                self.assertEqual(len(w)*t.PERIOD, 21715392)
                self.assertEqual(t.table(w), tuple(outputs))
                for i in (3, 8, 11):
                    part = t.table(w[:i*51])
                    self.assertEqual(part[:i], tuple(outputs[:i]))
                    self.assertTrue(all(part.count(v) == 1 for v in part[i:]))

    def test_domain(self):
        with self.assertRaises(ValueError):
            t.compile([0]*15)
        with self.assertRaises(ValueError):
            t.compile([16]*16)
        with self.assertRaises(ValueError):
            t.slot(True, 1, -1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_raw_merge_then_continue(self):
        for i in (1, 7):
            _, ticks, path = t.replay("DEO", i, "01101"*5, left="101", right="0111")
            self.assertEqual((ticks, path), (79836, (i, 3, 10, 2)))

    @unittest.skipUnless(os.environ.get("APEX_TRIO_FULL"), "two 1357212-tick raw orbits")
    def test_raw_slot(self):
        w = t.slot(True, 2, 7)
        paths = []
        for i in (2, 7):
            _, ticks, path = t.replay(w, i, "010111"*9, left="101", right="00111")
            self.assertEqual((ticks, path[-1]), (1357212, 7))
            paths.append(path)
        self.assertNotEqual(paths[0][7], paths[1][7])
        self.assertEqual(paths[0][8:], paths[1][8:])


if __name__ == "__main__":
    unittest.main()
