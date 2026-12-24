import random
import subprocess
import unittest

from research.general.channel.channel import observe
from research.general.orbits.orbits import cone, first, ports, sample, suffix, EXE
from research.general.rule30.rule30 import Row


class Orbits(unittest.TestCase):
    def test_suffix(self):
        rng = random.Random(131072)
        for n in (1, 2, 63, 64, 65, 129, 256, 512, 513, 907):
            for bits in ("0"*n, "".join(rng.choices("01", k=n-1))+"1"):
                row = Row(bits, -17, "10110", "00")
                for left in (-17, -72, 5, n+100):
                    windows = [(t, t+left, w) for t in (0, 1, 5, 66, 301)
                               for w in (1, 8, 31)]
                    expected = sample(row, windows, "python")[1]
                    for backend in ("python", "scalar", "auto"):
                        self.assertEqual(suffix(row, windows, backend)[1], expected)

    def test_suffix_invalid(self):
        for windows in ([], [(-1, 0, 1)], [(3, 3, 0)], [(2**63, 0, 1)],
                        [(2, 0, 1), (1, 1, 1)]):
            with self.assertRaises(ValueError):
                suffix(Row("1"), windows)
        with self.assertRaises(ValueError):
            suffix(Row("1", 0, "0", "001"), [(1, 0, 1)])
        if EXE.is_file():
            for payload in ("10 2 1", "10 0 3", "-1 0 1", "0 0 0"):
                result = subprocess.run([EXE, "auto", "--suffix"], input="11\n"+payload+"\n",
                                        text=True, capture_output=True)
                self.assertNotEqual(result.returncode, 0)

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

    def test_stationary_scan(self):
        row = Row("0110110110110010", -3, "1101", "10010")
        for ticks, n in ((0, 1), (31, 15), (63, 64), (64, 63), (511, 33), (512, 64)):
            for edit in (None, (0, -7), (ticks//2, -6+ticks//2), (4, 998)):
                windows = [(t, -7, n) for t in range(ticks+1)]
                raw = list(observe(row, windows, edit))
                for target in (raw[-1], "0"*n):
                    expected = raw.index(target) if target in raw else None
                    for backend in ("auto", "scalar", "python"):
                        _, t = first(row, target, ticks, backend, site=-7, flip=edit)
                        self.assertEqual(t, expected, (backend, target, ticks, edit))
        self.assertEqual(first(Row("0"), "1", 6, flip=(2, 0))[1], 3)
        self.assertIsNone(first(Row("0"), "1", 2, flip=(2, 0))[1])

    def test_column_scan(self):
        row = Row("0110110110110010", -3, "1101", "10010")
        for end, n in ((0, 1), (0, 64), (15, 16), (63, 64), (64, 63), (512, 64)):
            for edits in ([], [(0, -7)], [(0, 800)], [(5, -8), (7, 0), (7, 0), (0, -7)]):
                raw = "".join(observe(row, [(t, -7, 1) for t in range(end+1)], flips=edits))
                for target in (raw[-n:], "0"*n, "1"*n):
                    expected = raw.index(target)+len(target)-1 if target in raw else None
                    for backend in ("auto", "scalar", "python"):
                        _, t = first(row, target, end, backend, site=-7, flips=edits, vertical=True)
                        self.assertEqual(t, expected, (backend, target, end, edits))
        for backend in ("auto", "python"):
            self.assertIsNone(first(Row("0"), "00", 0, backend, vertical=True)[1])
            self.assertEqual(first(Row("0"), "00", 1, backend, vertical=True)[1], 1)
            self.assertEqual(first(Row("0"), "01", 1, backend, vertical=True, flip=(0, 0))[1], 1)

    def test_ports(self):
        rng = random.Random(713)
        row = Row("".join(rng.choices("01", k=907)), -115, "01001", "1010100")
        for n, count in ((1, 1), (3, 64), (32, 63), (63, 2), (64, 65), (65, 128),
                         (127, 129), (128, 64), (129, 218), (557, 218)):
            site, end = -63, 15
            edits = ((0, -70), (3, 7), (6, 10), (6, 10), (5, 8000))
            raw = list(observe(row, [(t, site, count+n-1) for t in range(end+1)], flips=edits))
            for word in (raw[-1][-n:], raw[3][:n], "1"*n):
                expected = next(((t, site+bits.index(word)) for t, bits in enumerate(raw)
                                 if word in bits), None)
                for backend in ("scalar", "auto", "python"):
                    result = ports(row, word, end, count, backend, site=site, flips=edits)
                    self.assertEqual(result[1], expected, (backend, n, count))
        for backend in ("auto", "python"):
            self.assertEqual(ports(Row("0"), "00", 0, 140, backend, site=-123)[1], (0, -123))
            self.assertEqual(ports(Row("0"), "1", 2, 130, backend, flip=(1, 129))[1], (2, 128))
            self.assertIsNone(ports(Row("0"), "1", 1, 130, backend, flip=(1, 129))[1])

    def test_bad_ports(self):
        for word, stop, count in (("", 1, 1), ("0", 1, 0), ("1", -1, 2), ("x", 0, 1)):
            with self.assertRaises(ValueError):
                ports(Row("0"), word, stop, count)
        for count, word in (("1", ""), ("0", "0"), ("2", "00"), ("3", "1"),
                            ("-1", "1"), ("1", "X1"), (str(2**64-1), "01")):
            result = subprocess.run([EXE, "auto", "--ports", count, word],
                                    text=True, input="01\n", capture_output=True)
            self.assertNotEqual(result.returncode, 0)

    def test_bad_scan(self):
        for word, stop in (("", 1), ("0"*65, 4), ("1", -1), ("x", 0)):
            with self.assertRaises(ValueError):
                first(Row("0"), word, stop)
        for word in ("", "1"*65, "000", "##"):
            r = subprocess.run([EXE, "auto", "--first", word], text=True, input="01\n",
                               capture_output=True)
            self.assertNotEqual(r.returncode, 0)

    def test_multiple_changes(self):
        # The order of unrelated edits is immaterial. At a shared tick all
        # samples read the old values and double flips cancel.
        checks = [(0, -2, 5), (1, -2, 5), (1, -2, 5), (2, -2, 5), (8, -2, 5),
                  (9, -2, 5), (10, -2, 5)]
        edits = [(8, 2), (1, 0), (1, 1), (0, 0), (1, 0), (2, -7)]
        row = Row("0")
        live = set()
        reference = []
        for t in range(11):
            reference.append("".join(str(int(i in live)) for i in range(-2, 3)))
            for u, site in edits:
                if u == t:
                    live.symmetric_difference_update({site})
            live = {i for i in range(-20, 21)
                    if (i-1 in live) != (i in live or i+1 in live)}
        for engine in ("auto", "python", "scalar"):
            self.assertEqual(sample(row, checks, engine, flips=edits)[1],
                             [reference[t] for t, _, _ in checks])
            for value in set(reference):
                got = first(row, value, 10, engine, site=-2,
                            flip=edits[0], flips=edits[1:]+[(0, 3000000)])
                self.assertEqual(got[1], reference.index(value))
            self.assertIsNone(first(row, "1", 10, engine, flips=[(2, 0), (2, 0)])[1])
            with self.assertRaises(ValueError):
                sample(row, checks, engine, flips=[(1, 1), (-2, 0)])
