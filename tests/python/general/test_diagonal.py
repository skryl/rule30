from research import REPO_ROOT
import itertools
from pathlib import Path
import subprocess
import unittest

from research.general.growing_word import diagonal as d
from research.general.orbits.orbits import sample


class GrowingTape(unittest.TestCase):
    def test_recode(self):
        for word in ("", "0", "00", "1023", "032110", "01230123"):
            native, states = d.replay(word, 14)
            self.assertIn(native, ("scalar", "avx2", "avx512", "python"))
            self.assertEqual(states[0], d.pad(word))
            for n, state in enumerate(states):
                self.assertEqual(len(state), len(states[0]) + 4*n)
                if n:
                    self.assertEqual(state[-4:], "3122")
                    self.assertEqual(d.previous(state), states[n-1])
            self.assertEqual(states[0][:-1].rstrip("0")[:-1], word)
        self.assertEqual(d.replay("1023", 7, "python")[1][-1],
                         "33222123203121321221211212012133122")

    def test_all_words(self):
        for length in range(5):
            for digits in itertools.product("0123", repeat=length):
                w = "".join(digits)
                self.assertEqual(d.previous(d.advance(w)), w)
                d.replay(w, 3, "python")

    def test_every_gate(self):
        for g in range(16):
            rows = [d.gate(g, a, b) for a, b in itertools.product(range(2), repeat=2)]
            for k, x in enumerate(rows):
                self.assertEqual((x[-4], x[-5]), divmod(k, 2))
                self.assertEqual(len(x.data), 22)
                self.assertEqual([x[j] for j in range(-40, 4) if j not in (-4, -5)],
                                 [rows[0][j] for j in range(-40, 4) if j not in (-4, -5)])
                a, b = divmod(k, 2)
                normal = d.report(g, a, b, 12, backend="python")[1]
                edited = d.report(g, a, b, 12, 4)[1]
                self.assertEqual(edited[:5], normal[:5])
                for i in range(5, 12):
                    self.assertNotEqual(edited[i][-1], normal[i][-1])
                # Observe a raw answer much later on the same unedited run.
                n = 1300
                _, r = sample(x, [(12+5*n, -11-3*n, 1)])
                self.assertEqual(int(r[0]), (g >> (a+2*b)) & 1)

    def test_search(self):
        self.assertEqual(d.search("scalar")[1], d.search("auto")[1])
        exe = REPO_ROOT.joinpath("diagonal_fast")
        for backend in ("avx2", "avx512"):
            p = subprocess.run([exe, backend, "22", "10"], capture_output=True, text=True)
            if "unsupported backend" not in p.stderr:
                self.assertEqual(p.returncode, 0, p.stderr)
                self.assertIn(d.search("scalar")[1], p.stdout)

    def test_arguments(self):
        for fn in (lambda: d.pad("25"), lambda: d.compile_aligned("012"),
                   lambda: d.report(17, 0, 1), lambda: d.report(7, 0, 0, 3, 4),
                   lambda: d.previous("0132")):
            with self.assertRaises(ValueError):
                fn()
