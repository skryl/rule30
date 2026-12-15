"""Full width-14 checks, plus an explicit recurrent width-30 witness."""

from hashlib import sha256
from itertools import product
import unittest

from prize_channel import (
    can_stay,
    double_step,
    example,
    follow,
    future,
    image,
    limit14,
    pairs,
    returns407,
    successors,
    wide_returns,
    witness,
)


def scalar(row, center, exterior):
    padded = [center, *row, exterior]
    return [a ^ (b | c) for a, b, c in zip(padded, padded[1:], padded[2:])]


class Channel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.limit = limit14()
        cls.main = future({407})

    def test_all_inputs_and_ranks(self):
        ranks = self.limit.ranks
        for x in range(1 << 14):
            bits = [(x >> i) & 1 for i in range(14)]
            for a, b in product((0, 1), repeat=2):
                row = scalar(scalar(bits, 0, a), 1, b)
                y = sum(bit << i for i, bit in enumerate(row))
                self.assertEqual(double_step(14, x, a, b), y)
                self.assertGreaterEqual(ranks[y], min(ranks[x]+1, 20))
        # Digest of all five reference bitplanes decoded to one byte per rank.
        self.assertEqual(sha256(ranks).hexdigest(),
                         "08ed84bd2193216185302af960151fc31e0bd657606a70a17f9538dddff52092")
        self.assertEqual(len(self.limit.sizes), 21)
        self.assertEqual(self.limit.sizes[-2:], (2437, 2436))
        self.assertEqual(image(self.limit.windows), self.limit.windows)
        self.assertEqual({x for x, r in enumerate(ranks) if r == 20}, self.limit.windows)

    def test_component_and_exterior(self):
        self.assertEqual(len(self.main), 2005)
        self.assertLessEqual(self.main, self.limit.windows)
        # Show that each vertex also reaches 407.
        back = {407}
        while True:
            new = {x for x in self.main if not successors(14, x).isdisjoint(back)}
            if new <= back:
                break
            back.update(new)
        self.assertEqual(back, self.main)
        outside = can_stay(self.limit.windows - self.main)
        self.assertEqual(len(outside), 9)
        self.assertEqual({d for d in "2345" if follow(outside, d) & outside}, {"4"})

    def test_gap_constraints(self):
        windows = self.limit.windows
        self.assertFalse(follow(windows, "1"))
        zeros = {x for x in windows if not x & 1}
        for _ in range(4):
            zeros = {x for x in image(zeros) if not x & 1}
        self.assertFalse(zeros)
        self.assertEqual(pairs(windows), set("22 24 25 33 35 42 43 44 45 52 53 54 55".split()))
        self.assertEqual(pairs(self.main), set("22 24 25 33 35 45 52 53 55".split()))
        for a, b, c in product("23", "234", "234"):
            if a != b:
                self.assertFalse(follow(windows, a+b+c))
        for n in range(1, 7):
            missing = {"".join(w) for w in product("35", repeat=n) if not follow(windows, w)}
            self.assertEqual(missing, {"353353"} if n == 6 else set())

    def test_triggers_do_not_trap_the_channel(self):
        for trigger in ("33", "5555555", "53535", "333333335"):
            self.assertEqual(future(follow(self.main, trigger)), self.main)
        for word in ("22", "4", "33", "3553", "3535353", "33333333"):
            self.assertTrue(follow(self.main, word))

    def test_local_exclusions_before_entry(self):
        full = set(range(1 << 14))
        self.assertEqual(len(follow(full, "353353")), 52)
        self.assertFalse(follow(image(full), "353353"))
        self.assertFalse(follow(full, "5553353"))
        for part in ("555335", "553353"):
            self.assertTrue(follow(self.limit.windows, part))

    def test_explicit_loops(self):
        traces = returns407()
        cases = {
            "short": (407, 407, [3, 5]),
            "enter": (407, 15975, [3]),
            "loop": (15975, 15975, [5]),
            "exit": (15975, 407, [5, 5]),
        }
        for name, (start, end, gaps) in cases.items():
            path = traces[name]
            states = path["states"]
            self.assertEqual((states[0], states[-1], path["gaps"]), (start, end, gaps))
            self.assertLessEqual(set(states), self.limit.windows)
            self.assertEqual(len(path["inputs"]), len(states) - 1)
            for i, (a, b) in enumerate(path["inputs"]):
                self.assertEqual(double_step(14, states[i], a, b), states[i+1])
            hits = [i for i, x in enumerate(states) if x & 1]
            self.assertEqual([b-a for a, b in zip(hits, hits[1:])], gaps)

    def test_three_state_witness(self):
        for x, d, y in ((407, "3", 871), (407, "3", 15975), (871, "5", 407),
                        (15975, "5", 871), (15975, "5", 15975)):
            self.assertIn(y, follow({x}, d))
        # Start partway through the preceding five for 0..4 leading zeros.
        for x, y in ((871, 407), (15975, 871), (15975, 15975)):
            path = witness(x, y, "5")["states"]
            self.assertLessEqual(set(path), self.limit.windows)
            for zeros in range(5):
                self.assertEqual([v & 1 for v in path[-zeros-1:]], [0]*zeros + [1])

    def test_wider_loops(self):
        self.assertEqual(wide_returns(), (15, 2, [7, 9, 11, 13, 15]))

    def test_example(self):
        word = example(64)
        hits = [j for j, b in enumerate(word + "1") if b == "1"]
        gaps = "".join(str(b-a) for a, b in zip(hits, hits[1:]))
        self.assertEqual([len(part) for part in gaps.split("3")[1:9]], [7, 9, 9, 7, 9, 7, 7, 9])
        for bad in ("2", "4", "33", "3553", "3535353"):
            self.assertNotIn(bad, gaps)
        # A finite check of the indexing in the general argument in PRIZE_CHANNEL.md.
        for d in range(1, 101):
            for k in range(128):
                size = d + 99
                self.assertNotEqual(word[k:k+size], word[k+d:k+d+size])
