from itertools import product
import unittest

from research.track.post import track_post as post


class PostTests(unittest.TestCase):
    def test_vertical(self):
        for tape in ("0", "1", "00", "10", "01", "11", "101"):
            a = post.replay(tape, ("",), 600, "python", literal=True)
            b = post.replay(tape, ("",), 600, "python", width=3)
            self.assertEqual(a, b)
            self.assertEqual("".join(str(x.bit) for x in a.heads), tape)
            self.assertEqual(a.pops, a.completions)
            self.assertEqual(a.completions[-1], 8**len(tape))
            self.assertIsNotNone(a.halt_sample)

    def test_first_pass(self):
        for tape in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                a = post.replay(tape, rules, 1600, "python")
                for k, c in enumerate(a.pops):
                    y = a.heads[k]
                    self.assertEqual(c, y.age+(1 if y.bit else 3)*8**k)
                    if k < len(a.completions) and not y.bit:
                        self.assertEqual(c, a.completions[k])

    def test_word_return(self):
        for bits in product("01", repeat=3):
            word = "".join(bits)
            a = post.replay("1", (word, ""), 8200, "python")
            # The survivor is empty. Every matching post is eight
            # places apart and exactly body(word) must be visited.
            self.assertEqual(a.completions[0], 8*(1+post.body(word)))
            self.assertEqual(a.heads[1].bit, int(word[0]))

    def test_last_sample(self):
        for tape, t in (("0", 12), ("1", 12), ("00", 77), ("101", 535)):
            self.assertIsNone(post.replay(tape, ("",), t-1, "python").halt_sample)
            self.assertEqual(post.replay(tape, ("",), t, "python").halt_sample, t)

    @unittest.skipUnless(post.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for word in ("01", "11"):
            a = post.replay(word, ("0", "10"), 66000)
            b = post.replay(word, ("0", "10"), 66000, "scalar")
            self.assertEqual(a[1:], b[1:])
            if word == "01":
                self.assertEqual(a.heads[2], (2496, 2442, 1, 2510))
                self.assertEqual(a.pops, [56, 64, 2560, 20480, 32768])
                self.assertEqual(a.halt_sample, 32805)
            else:
                self.assertEqual(a.heads[2], (19776, 19720, 0, 19790))
                self.assertIsNone(a.halt_sample)


if __name__ == "__main__":
    unittest.main()
