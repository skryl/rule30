from unittest import TestCase

from research.general.cook.cook import interval, occurrences
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words


class TestCook(TestCase):
    def test_all_short_words(self):
        for seed in [Row("1"), Row("", 7, "1011", "010"), Row("100", -8, "00", "11100")]:
            for w in words(4):
                if not w:
                    continue
                for temporal in (True, False):
                    last = 13
                    n = len(w)
                    x, y = interval(seed, n, last)
                    x, y = x-81, y+81
                    cone = ["".join(map(str, r)) for r in seed.cone(x, y+n, last+n)]
                    expected = []
                    for t in range(last+1):
                        a, z = interval(seed, n, t)
                        def match(i):
                            if temporal:
                                return "".join(cone[t+j][i-x] for j in range(n)) == w
                            return cone[t][i-x:i-x+n] == w
                        j = next((i for i in range(a, z+1) if match(i)), None)
                        if j is not None:
                            expected.append((t, j))
                        else:
                            self.assertFalse(any(match(i) for i in range(x, y+1)))
                    self.assertEqual(list(occurrences(seed, w, last, temporal)), expected)

    def test_rule_110_words_do_occur_in_rule_30(self):
        # The criterion transfers. These specific signal strings do not.
        for w, vertical, known in [("01101001101000", False, (73, 11)),
                                   ("110101010111111", True, (199, 90))]:
            seed = Row("1")
            t, x = next(occurrences(seed, w, 256, vertical))
            self.assertEqual((t, x), known)
            views = [(t+i, x, 1) for i in range(len(w))] if vertical else [(t, x, len(w))]
            self.assertEqual("".join(sample(seed, views)[1]), w)

    def test_translated_copies(self):
        # The initial suffix from ray −6 to the right of the lone one
        # has period dividing 2^7. The time word reaches left by six.
        for i, length, vertical in [(-4, 6, False), (-2, 5, True)]:
            views = [(n*128+t, n*128+i, 1 if vertical else length)
                     for n in range(5) for t in range(length if vertical else 1)]
            obs = sample(Row("1"), views)[1]
            self.assertEqual(obs, obs[:len(obs)//5]*5)

    def test_bad_inputs(self):
        for w, t in [("", 5), ("012", 0), ("0", -1)]:
            with self.assertRaises(ValueError):
                list(occurrences(Row(""), w, t))
