from itertools import product
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.track_chime.flights.track_chime_flights import compile_runner, fly, install, pack
from research.track_chime.parity.track_chime_parity import flags, replay, run


def source(rules, word, bound):
    # A separate check using the tag word and absolute ages.
    age = 1+pack(word)
    heads, mirrors = [], []
    i, q = 0, 1
    while True:
        n = (1+pack(word))*q-age
        t = 2*n+i
        decision = t+(4*q if word else 2*q)
        if decision >= bound:
            break
        heads.append((decision, i, word[:1] or "E"))
        if not word:
            out = decision+i
            return heads, mirrors, out if out < bound else None
        app = rules[i % len(rules)] if word[0] == "1" else ""
        if app:
            reflection = t+8*q+2*pack(app)*q*8**len(word)
            if reflection < bound:
                mirrors.append((reflection, i))
        word = word[1:]+app
        q *= 8
        i += 1
    return heads, mirrors, None


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class ParityTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.exe = Path(tmp.name)/"flights"
        compile_runner(cls.exe)

    def test_four_programs(self):
        _, rows = replay(self.exe)
        self.assertEqual([t for _, _, t in rows], [252, None, 2046, 1994])
        self.assertEqual(["".join(a[2] for a in heads) for heads, _, _ in rows],
                         ["10E", "111111", "110E", "011E"])
        self.assertEqual(rows[1][1], [(56, 0), (505, 1), (4090, 2), (32763, 3), (262140, 4)])
        self.assertEqual(replay(self.exe, 4096, "scalar")[1], replay(self.exe, 4096)[1])

    def test_short_tapes(self):
        tapes = ["".join(w) for k in range(4) for w in product("01", repeat=k)]
        count = 2048
        for a in range(0, len(tapes), 4):
            part = tapes[a:a+4]
            rows = [install(t) for t in part+[""]*(4-len(part))]
            _, streams = fly(self.exe, rows, count)
            for tape, stream in zip(part, streams):
                bits = bytes(flags(stream))
                self.assertTrue(set(bits) <= {0, 1})
                for rules in product(("", "0", "1", "10", "01"), repeat=2):
                    self.assertEqual(run(rules, iter(bits), 2*count), source(rules, tape, 2*count),
                                     (rules, tape))

    def test_unmarked_latches(self):
        depths = [4, 0, 7, 4, 2, 1, 0, 3, 4, 11, 4]
        expected = [sum(i < d for i in set(depths[:n])) % 2 for n, d in enumerate(depths)]
        self.assertEqual(list(flags(iter(depths))), expected)
        self.assertEqual(run(("0",), (0, 1), 3), ([(2, 0, "E")], [], 2))
