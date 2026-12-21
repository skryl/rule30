import unittest
from itertools import combinations

from research.general.grid_revisit import grid_revisit_majority_phase as m
from research.general.orbits.orbits import sample


class PhaseTest(unittest.TestCase):
    def test_pins_and_delay(self):
        pins = m.layout(10)[0]
        self.assertEqual(pins, (1, 3, 4, 6, 7, 9, 15, 16, 24, 25))
        for k in range(2, 9):
            phases = set()
            for i in range(1 << k):
                word = f"{i:0{k}b}"
                t, raw = m.encode(word)
                phases.add(t)
                self.assertEqual("".join(raw[p] for p in pins[:k]), word)
                _, earlier = m.encode(word[:-1])
                self.assertTrue(raw.startswith(earlier))
                _, other = m.encode(word[:-1]+str(1-int(word[-1])))
                self.assertEqual(raw[:-1], other[:-1])
                self.assertNotEqual(raw[-1], other[-1])
                self.assertEqual(raw, sample(m.Row("1"), [(t, t+1-len(raw), len(raw))], "python")[1][0][::-1])
            self.assertEqual(phases, set(range(1 << k)))

    def test_two_bare_operands(self):
        histories = set()
        for i in range(64):
            word = f"{i:06b}"
            row = m.load(word[:4], word[-2:])
            for j in (0, 1):
                flip = m.load(word[:4], f"{(i%4)^(1<<j):02b}")
                self.assertEqual([k for k, (x, y) in enumerate(zip(row.data, flip.data)) if x != y], [j])
            _, triples = sample(row, [(t, t+row.start, 4) for t in range(33)])
            histories.add("".join(s[0] for s in triples))
            for old, new in zip(triples, triples[1:]):
                for j in range(2):
                    a, b, c = map(int, old[j:j+3])
                    self.assertEqual(int(new[j]), a ^ (b | c))
            trits = "".join(str(min(int(w[:2], 2), 2)) for w in triples)
            self.assertEqual(m.profile(row, len(row.data), len(triples)), trits)
        self.assertEqual(len(histories), 64)

    def test_common_receiver(self):
        for a, b in combinations([f"{i:04b}" for i in range(16)], 2):
            p = m.compile_pair(a, b)
            self.assertIn(len(p.stock), (137, 138))
            values = tuple(p.read(m.load(w[:-2], w[-2:], p.stock), "python")[1] for w in (a, b))
            self.assertEqual(values, p.bits)
            self.assertEqual(sum(values), 1)

    def test_delayed_contact(self):
        a, b = "0101111011", "0000100111"
        p = m.compile_pair(a, b)
        self.assertEqual((p.width, len(p.stock), p.ticks), (19, 138, 115))
        for state, expected in zip((a, b), (1, 0)):
            self.assertEqual(p.read(m.load(state[:-2], state[-2:], p.stock))[1], expected)

    def test_invalid(self):
        for a, b in (("10", "11"), ("0101", "0101"), ("0100", "10000"), ("001x", "0101")):
            with self.assertRaises(ValueError):
                m.compile_pair(a, b)


if __name__ == "__main__":
    unittest.main()
