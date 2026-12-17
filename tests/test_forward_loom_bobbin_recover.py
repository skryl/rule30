from itertools import product
from random import Random
from unittest import TestCase

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.recover.forward_loom_bobbin_recover import code, erase, odd_timer, reset, suffix, time


class TestRecover(TestCase):
    def test_odd_timers(self):
        for n in range(13):
            for k in range(4):
                phases = (4,)*(2*n+1)
                word = odd_timer(n, k)
                self.assertEqual(drive(phases, word), (phases, (3,)*k))
                self.assertLessEqual(len(word), 13*(n+1)**3)

    def test_any_histories(self):
        rng = Random(33)
        for n in range(19):
            s = tuple(rng.choices(range(5), k=n))
            t = tuple(rng.choices(range(5), k=n))
            for target in ((), (4,), (0, 1, 2, 3, 4)*3):
                u = code(s, t, target)
                self.assertEqual(drive(s, u), (t, target))
                self.assertLessEqual(len(u), 60*((n+1)//2)**3+5*len(target))

    def test_concrete_erasure(self):
        for n in range(4):
            for w in product(range(5), repeat=n):
                for p in range(5):
                    s = erase(p, w)
                    self.assertEqual(s[0], p)
                    self.assertEqual(drive(s, w)[1], ())
                    self.assertLessEqual(len(s), time(w))

    def test_reset_on_real_fifo(self):
        for p in range(5):
            for w in ((), (4,), (0, 1, 2, 3, 4), (1, 1, 0, 2, 4, 4, 3)):
                n = len(erase(p, w))
                for target in ((3, ()), (2, (1, 4, 0)), (4, (3,)*3)):
                    for m in (n, n+3):
                        k, suffix_word = reset(p, w, target, m)
                        state = (p, w+suffix_word)
                        for _ in range(k):
                            state = send(*state)
                        self.assertEqual(k, m)
                        self.assertEqual(state, target)
                        self.assertLessEqual(len(suffix_word),
                                             60*((k+1)//2)**3+5*len(target[1]))

    def test_requirements(self):
        with self.assertRaises(ValueError):
            code((1,), (), ())
        with self.assertRaises(ValueError):
            suffix((), (), (0, ()))
        with self.assertRaises(ValueError):
            suffix((4,), (1,), (0, ()))
        with self.assertRaises(ValueError):
            reset(1, (1,), (0, ()), 0)
