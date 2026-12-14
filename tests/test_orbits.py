import random
import subprocess
import unittest

from channel import observe
from orbits import cone, sample, EXE
from rule30 import Row


class Orbits(unittest.TestCase):
    def test_tails(self):
        x = Row("1101", -3, "01101", "1100")
        for a in range(-16, 11):
            for b in range(a, 20):
                self.assertEqual(cone(x, a, b), "".join(str(x[i]) for i in range(a, b)))

    def test_cone(self):
        gen = random.Random(30)
        for backend in ("scalar", "auto", "avx2", "avx512"):
            trial = subprocess.run([EXE, backend], input="1\n0 0 1\n", text=True, capture_output=True)
            if trial.returncode and backend.startswith("avx") and "unsupported" in trial.stderr:
                continue
            self.assertEqual(trial.returncode, 0)
            for width in (1, 63, 64, 65, 256, 511, 512, 513, 768, 1025):
                row = Row("".join(gen.choices("01", k=width)), -17, "1110", gen.choice(["0", "110"]))
                checks = [(0, -23, width+32), (1, 0, 60), (7, 5, 4),
                          (7, -20, 9), (246, -46, 62), (590, 0, 1)]
                name, raw = sample(row, checks, backend)
                if backend != "auto":
                    self.assertEqual(name, backend)
                self.assertEqual(raw, list(observe(row, checks)))
                flip = (7, width//2 - 17)
                _, raw = sample(row, checks, backend, flip=flip)
                self.assertEqual(raw, list(observe(row, checks, flip)))

    def test_flip_in_blank_tail(self):
        row = Row("0")
        for flip in [(0, 1023), (2, 511), (2, -1024), (25, 8)]:
            j = flip[1]
            checks = [(0, -42, 102), (2, j, 1), (2, j-2, 7),
                      (3, j-1, 3), (24, j-24, 49)]
            expected = list(observe(row, checks, flip))
            for backend in ["auto", "scalar", "python"]:
                self.assertEqual(sample(row, checks, backend, flip=flip)[1], expected)
        with self.assertRaises(ValueError):
            sample(row, checks, flip=(-1, 0))

    def test_bad_input(self):
        for data in ("a\n", "001\n1 1 1\n", "01\n1\n", "00100\n2 0 1\n1 0 1\n"):
            r = subprocess.run([EXE, "auto"], text=True, input=data, capture_output=True)
            self.assertNotEqual(r.returncode, 0)
