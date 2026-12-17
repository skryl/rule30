from itertools import product
import unittest

from research.general.duet_clock import duet_clock as d
from research.general.orbits import orbits


class Clock(unittest.TestCase):
    def test_every_function_is_eight_keys(self):
        self.assertEqual(set(d.CODES), {"".join(p) for p in product("0123", repeat=4)})
        for f, script in d.CODES.items():
            self.assertEqual(len(script), 8)
            v = "0123"
            for letter in script:
                v = d.compose(v, d.KEYS[letter])
            self.assertEqual(v, f)

    def test_two_live_registers(self):
        fs = [d.transition("86"), d.transition("3A")]
        self.assertEqual(fs, ["0221", "1302"])
        self.assertEqual(d.replay(fs, 3, extra=1234)[1],
                         [(150, 2116, 2148, 3), (3190, 1060, 1092, 1), (6230, 4, 36, 3)])
        before = d.seed(fs, 0)
        for state in range(4):
            after = d.seed(fs, state)
            self.assertEqual(before.start, after.start)
            changed = [j+before.start for j, (a, b) in enumerate(zip(before.data, after.data.ljust(len(before.data),"0"))) if a != b]
            changed += [j+before.start for j in range(len(before.data),len(after.data)) if after.data[j] == "1"]
            self.assertEqual(changed, [j for j,b in [(2174,state&1),(2197,state>>1)] if b])

    def test_fixed_time(self):
        for word in ("", "01", "10", "101", "100", "1101", "1010", "110010"):
            _, steps = d.replay(d.recognize(word))
            self.assertEqual(steps[-1], (150+3040*(len(word)+1), 4, 36, int("101" in word)))
        self.assertEqual(d.replay(["1302"], 2, flip=True)[1][-1][-1], 2)

    def test_ordinary_and_native(self):
        fs = ["2031", "0322"]
        self.assertEqual(d.replay(fs, 1, backend="python")[1], d.replay(fs, 1)[1])

    def test_full_left_phase(self):
        x = d.seed([], 2, full=True)
        y = d.seed([], 2)
        self.assertEqual(orbits.cone(x, y.start, 88), orbits.cone(y, y.start, 88))
        far = orbits.cone(x, x.start-310, x.start+1)
        self.assertEqual(far[0], far[155])
        self.assertEqual(far[0], far[-1])

    def test_invalid(self):
        for s in ("0", "0304", "GT"):
            with self.assertRaises(ValueError):
                d.transition(s)
        with self.assertRaises(ValueError):
            d.recognize("2")
        with self.assertRaises(ValueError):
            d.seed(["1111"], margin=30)
