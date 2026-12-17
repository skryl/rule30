import unittest

from research.flare.intercept.flare_intercept import PERIOD, Pin, encode, follow, inputs, replay


class Intercept(unittest.TestCase):
    def test_one_initial_cell(self):
        for m in (1, 2, 7):
            idle, active = map(encode, inputs(m))
            s = 21+286*(4*m+1)
            self.assertEqual([i for i in range(s-160, s+160) if idle[i] != active[i]], [s])
            self.assertEqual((idle[s], active[s]), (0, 1))
            self.assertEqual((idle.left, idle.right), (active.left, active.right))

    def test_read_and_detector(self):
        for m in (1, 2, 3, 7, 12):
            quiet, marked = inputs(m)
            self.assertEqual(replay(quiet)[1:], (None,)*4)
            empty = PERIOD*(4*m+1)
            turn = Pin(PERIOD*(2*m+1), 21+572*m, 1, 0)
            self.assertEqual(replay(marked)[1:], (turn, empty, empty+39, empty+40))

    def test_no_length_given_to_reader(self):
        for m in range(1, 5):
            for word in inputs(m):
                _, visits = follow(encode(word), 4*m+2)
                steps = [r.site-l.site for l, r in zip(visits, visits[1:])]
                self.assertEqual(steps, [-286 if p.bit else 286 for p in visits[:-1]])
                self.assertEqual(visits[0].site, -265)
                self.assertEqual("".join(str(p.head) for p in visits[:len(word)]), word)

    def test_scalar(self):
        for word in inputs(2):
            self.assertEqual(replay(word, "python")[1:], replay(word)[1:])

    def test_domain(self):
        for w in ("", "0", "11", "1001", "01011"):
            with self.assertRaises(ValueError):
                encode(w)
