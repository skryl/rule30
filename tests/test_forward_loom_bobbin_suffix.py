from itertools import product
import unittest

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import generations, raw, scan, send
from research.forward_loom_bobbin.suffix.forward_loom_bobbin_suffix import budget, compile_suffix, shorten, step
from research.general.rule30.rule30 import words


class Suffix(unittest.TestCase):
    def test_rotation(self):
        for n in range(1, 6):
            for w in product(range(5), repeat=n):
                ps, v = shorten(w)
                self.assertLess(len(v), n)
                self.assertLessEqual(len(ps), 3*n+1)
                for p in ps:
                    w = step(p, w)
                self.assertEqual(w, v)

    def test_all_states(self):
        for n in range(5):
            for prefix in (w for w in words(n) if len(w) == n):
                for q in (None, 0, 1, 2, 3, 4):
                    counts = set()
                    for target in ("", "1", "01000", "001000", "011101"):
                        t = compile_suffix(prefix, target, write=q)
                        counts.add(t.sweeps)
                        if q is None:
                            self.assertLessEqual(t.sweeps, budget(2*n)+3)
                            self.assertLessEqual(len(t.suffix)+1, 5**t.sweeps*(len(target)+1))
                        else:
                            self.assertTrue(t.tape.startswith(prefix))
                            self.assertEqual(len(t.tape) % 5, q)
                            self.assertLessEqual(t.sweeps, budget(4*prefix.count("1"))+2)
                            self.assertLessEqual(len(t.suffix)+1,
                                                 5**(t.sweeps+1)*(len(target)+1))
                        s = scan(0, t.tape)
                        for _ in range(t.sweeps):
                            s = send(s.write, s.ones)
                        self.assertEqual(s, scan(0, target))
                    self.assertEqual(len(counts), 1)

    def test_future_queue(self):
        for prefix, q in (("11", None), ("00000", None), ("001", 4), ("1", 0)):
            for target in ("", "010000", "001000", "01110"):
                t = compile_suffix(prefix, target, write=q)
                limit = 12000
                # Compute command dates directly, retaining the full binary tape.
                date, tape, _ = list(generations(t.tape, t.sweeps+1))[-1]
                self.assertLess(date, limit)
                tail = raw(target, len(target)+35)[len(target):]
                self.assertEqual(tape, tail[0])
                self.assertEqual(raw(t.tape, date+35)[date:], tail)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            compile_suffix("0", "1", write=5)
        with self.assertRaises(ValueError):
            shorten(())
