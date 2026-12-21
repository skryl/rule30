from itertools import product
from unittest import TestCase

from research.track.spool.spindle_portal_shade_latch_rotor import (
    COMMANDS, ENCODE, WORDS, frames, install, replay, state,
)


class RotorTest(TestCase):
    def trace(self, data, flag, code):
        _, pair, words = replay(data, flag, code)
        q = min(3, data.count("1"))
        self.assertEqual(pair, f"{q >> 1}{1-(q & 1)}")
        r = ENCODE[flag][q]
        self.assertEqual(len(words), len(code)+1)
        self.assertEqual(words[0], f"{WORDS[r]:09b}")
        for op, word in zip(code, words[1:]):
            r = int(COMMANDS[op].action[r])
            self.assertEqual(word, f"{WORDS[r]:09b}")
        return tuple(map(state, words))

    def test_all_frames(self):
        for code in ("", "A", "P", "AP", "PA", "PAAAPAPAAA", "A"*64):
            states = set()
            for data, flag in product(("000", "100", "011", "111"), (0, 1)):
                states.add(self.trace(data, flag, code)[-1])
            self.assertEqual(states, set(range(8)))

    def test_count_and_dimensions(self):
        code = "AAPAPPA"
        for data, flag in product(("", "0", "10101", "111111", "01011010"), (0, 1)):
            m = len(data)
            row = install(data, flag, code)
            self.assertEqual((row.left, row.right), ("0", "0"))
            self.assertEqual(row.start, 1-290-713*m-4*3-3*60)
            t, x, w = list(frames(m, code))[-1]
            self.assertEqual((t, x, w), (203+495*m+4*2+3*41, t+row.start, 9))
            self.trace(data, flag, code)

    def test_independent_sites(self):
        code = "AAPAPPA"
        m = 4
        baseline = install("0"*m, 0, code)
        changed = []
        for i in range(m+1):
            data = "".join(str(int(j == i)) for j in range(m))
            y = install(data, int(i == m), code)
            self.assertEqual(y.start, baseline.start)
            delta = {j for j, (u, v) in enumerate(zip(baseline.data[::-1], y.data[::-1]))
                     if u != v}
            start = 22+713*i
            end = start+713 if i < m else 1-y.start
            self.assertTrue(delta)
            self.assertTrue(all(start <= j < end for j in delta))
            changed.append(delta)
        for word in product("01", repeat=m+1):
            y = install("".join(word[:-1]), int(word[-1]), code)
            expect = set().union(*(d for x, d in zip(word, changed) if x == "1"))
            self.assertEqual({j for j, (u, v) in enumerate(zip(baseline.data[::-1], y.data[::-1]))
                              if u != v}, expect)

    def test_scalar(self):
        for data, flag in product(("", "101", "01101"), (0, 1)):
            self.assertEqual(replay(data, flag, "APPA")[1:],
                             replay(data, flag, "APPA", backend="scalar")[1:])

    def test_invalid(self):
        for args in (("2", 1, ""), ("", 2, ""), ("", 0, "Q")):
            with self.assertRaises(ValueError):
                install(*args)
