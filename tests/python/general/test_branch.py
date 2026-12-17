import itertools
import random
import subprocess
import unittest

from research.general.branches import branch
from research.general.weighted.weighted import signs


class Branch(unittest.TestCase):
    def test_inverse(self):
        r = random.Random(30)
        for name in ("scalar", "auto", "avx2", "avx512"):
            trial = subprocess.run([branch.INVERSE_EXE, name], text=True, input="0\n0\n1\n",
                                   capture_output=True)
            if name.startswith("avx") and "unsupported" in trial.stderr:
                continue
            self.assertEqual(trial.returncode, 0)
            for ticks, size in zip((0, 1, 2, 3, 24, 47, 48, 49, 96, 769),
                                   (1, 8, 11, 5, 63, 64, 65, 137, 384, 267)):
                target = "".join(r.choices("01", k=size))
                self.assertEqual(branch.preload(ticks, target, name),
                                 branch.preload(ticks, target, "python"))

    def test_reuse(self):
        # Both seeds have the very same left program through every stage.
        commands = branch.compile_program([("1", "zero")], {"zero": ""})
        short = branch.encode(commands, 0, repeats=3)
        long = branch.encode(commands, 1, repeats=6)
        self.assertEqual(short.data[:-16], long.data[-len(short.data):-16])
        for flag in (0, 1):
            raw = branch.replay(commands, flag, right="1011", repeats=6)["samples"]
            self.assertEqual([(s["tick"], s["site"], s["flag"]) for s in raw],
                             [(6180*i, 8-3209*i, flag ^ (i%2)) for i in range(7)])

    def test_each_map(self):
        commands = ("", signs("+"))
        for x, y, b in itertools.product((0, 1), repeat=3):
            stage = branch.stage(commands[x], commands[y])
            result = branch.replay([stage], b, repeats=3)
            expected = [b]
            for _ in range(3):
                expected.append((x, y)[expected[-1]])
            self.assertEqual([s["flag"] for s in result["samples"]], expected)

    def test_choice(self):
        # Zero takes the first branch, one takes the second. An input
        # change switches which expression is used in the next stage.
        seeds = []
        for x in (".", "+", "-"):
            commands = branch.compile_program([("x", "1"), ("1", "y")], dict(x=x, y="."))
            raw = branch.replay(commands, 0, "BP")["samples"]
            self.assertEqual([s["flag"] for s in raw], [0, int(x != "."), int(x == ".")])
            self.assertEqual([s["site"] for s in raw], [8, -19041, -38090])
            self.assertEqual([s["tick"] for s in raw], [0, 37284, 74568])
            row = branch.encode(commands, 0, "BP")
            seeds.append(row.data[:-16-len(commands[0][0])])
        self.assertEqual(len(set(seeds)), 1)

    def test_continuation(self):
        out = branch.replay([], 1, "BP")
        self.assertEqual([s["flag"] for s in out["samples"]], [1])
        with self.assertRaises(ValueError):
            branch.replay([], 0, repeats=1)
