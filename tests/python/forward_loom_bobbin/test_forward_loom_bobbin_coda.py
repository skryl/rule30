from random import Random
from unittest import TestCase

from research.forward_loom_bobbin.coda.forward_loom_bobbin_coda import TIME, replay, route, spans
from research.forward_loom_bobbin.exit.forward_loom_bobbin_exit import PATH, Profile, residual
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.recover.forward_loom_bobbin_recover import code


class TestCoda(TestCase):
    def test_clocks_against_literal_compiler(self):
        rng = Random(2424)
        for n in range(2, 15):
            s = tuple(rng.choices(range(5), k=n))
            t = tuple(rng.choices(range(5), k=n))
            for target in ((), (1,), tuple(rng.choices(range(5), k=100))):
                word = code(s, t, target)
                dates = list(spans(s, t, Profile.of(target)))
                self.assertEqual(len(dates), n)
                for p, q, length in zip(s, t, dates):
                    self.assertEqual(length, Profile.of(word).span())
                    z, word = send(p, word)
                    self.assertEqual(z, q)
                self.assertEqual(word, target)

    def test_erasures(self):
        self.assertEqual(TIME, 84)
        for a in (0, 1):
            path = route(a)
            self.assertEqual(path[0], PATH[a][-1])
            self.assertEqual(len(path), TIME)
            self.assertEqual(drive(path, residual(a))[1], ())

    def test_synchronized(self):
        runs = [replay(1, "10000", "", a) for a in range(2)]
        self.assertEqual([r.cleanup for r in runs], [84, 84])
        self.assertEqual([r.target for r in runs], ["10000", ""])
        self.assertEqual([r.cells for r in runs], [286026159]*2)
        self.assertEqual([r.rows[-1].high_command for r in runs], [1289605018]*2)
        for a, r in enumerate(runs):
            self.assertEqual([x.phase for x in r.rows], [2, 2, 2, 3])
            self.assertEqual([int(x.pair, 2) for x in r.rows], [(2*a+i) % 4 for i in range(1, 5)])

    def test_input_errors(self):
        with self.assertRaises(ValueError):
            replay(0, "", "", 1)
        with self.assertRaises(ValueError):
            replay(1, "", "", 2)
