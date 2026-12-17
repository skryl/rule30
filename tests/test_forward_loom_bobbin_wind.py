from unittest import TestCase

from research.forward_loom_bobbin.duet.forward_loom_bobbin_duet import Machine
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import step
from research.forward_loom_bobbin.wind.forward_loom_bobbin_wind import Run, install, run


class TestWind(TestCase):
    def test_all_leaders(self):
        for d in range(5):
            for r in (0, 1, 2, 4):
                w = (3,)*d+(r,)
                trials = []
                for p in (3, 4):
                    u = send(7-p, send(p, w).ones).ones
                    trials.append(u and u[0] in (0, 1, 4))
                self.assertTrue(any(trials))

    def test_binary(self):
        for w in ("", "3", "03324", "33330"):
            m = Machine()
            word = install(m, w, 0)
            result = run(w, 0)
            tape = "".join(m.raw(word, j) for j in range(result.cells))
            t = 0
            for _ in range(result.sweeps):
                t, tape = step(t, tape)
            self.assertEqual(t, result.command)
            self.assertEqual(len(scan(t, tape).ones), result.total)

    def test_order_matters(self):
        self.assertEqual(run("0", 1), Run(942586, 8, 2997189, 5, 0, 78125))
        self.assertEqual(run("33330", 1), Run(4692586, 8, 11777064, 0, 3, 33750))
        self.assertEqual(run("333", 1).total, 0)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            run("5", 1)
        with self.assertRaises(ValueError):
            run("2", -1)
