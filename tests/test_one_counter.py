"""One external counter. Check raw dynamics, serialization and source semantics."""
from itertools import product
from pathlib import Path
import shutil
import subprocess
import unittest

from research.compass_queue.overview.compass_queue import encode
from research.general.one_counter.one_counter import Device, Meter, Table, bits, evolve, invert, replay
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


def example(first="1"):
    return Table(Program((first, "")), 1)


class OneCounterTest(unittest.TestCase):
    def test_finite_seed(self):
        for n in range(1, 6):
            table = Table(Program(("1"*n,)*n), 0)
            for word in words(4):
                seed = table.seed(word)
                self.assertEqual(len(seed) % table.block, 1)
                if word:
                    self.assertTrue(seed.endswith(word))
                    pad = len(seed)-len(word)
                    self.assertEqual((seed[:pad], pad % n), ("0"*pad, 0))
                else:
                    self.assertEqual(seed, "0")

    def test_inverse(self):
        for s in words(8):
            for far, near in product(range(2), repeat=2):
                v = [far, near, *map(int, s), 0, 0]
                y = [a ^ (b | c) for c, b, a in zip(v, v[1:], v[2:])]
                self.assertEqual(list(invert(near, far, iter(y))), list(map(int, s)))

    def test_first_one(self):
        for n, count, skip in product(range(1, 17), range(17), range(2)):
            x = [0]*(n-1)+[1, 0, 1]
            m = Meter(count)
            self.assertEqual(m.gap(x, x, skip), n > count)
            self.assertEqual(m, Meter(0 if skip and n > count else max(n, count)))

    def test_width_scale_and_equality(self):
        for rate, count, n, radix in product((1, 2, 4, 12), range(26), range(9), (1, 8, 8**257)):
            m = Meter(count)
            self.assertEqual(m.width(range(n), range(n), rate, radix), n*rate > count)
            self.assertEqual(m, Meter(count*radix if n*rate > count else count))

    def test_all_small_inputs(self):
        for rules in product(("", "0", "1"), repeat=2):
            for word in ("", "0", "1"):
                table = Table(Program(rules), 0)
                reader, events, _, _ = replay(table, word, 60*table.period)
                self.assertEqual(reader.mode, "hit" if word == "1" else "dead")
                self.assertEqual(events[-1].label, "1" if word == "1" else "empty")

    def test_generated_mark(self):
        table = example()
        reader, events, _, _ = replay(table, "1", 30977)
        self.assertEqual([(e.tick, e.phase, e.label, e.count) for e in events],
                         [(256, 0, "opening", 16), (2304, 0, "1", 196608),
                          (2306, 0, "countdown", 196544), (14592, 1, "opening", 24),
                          (30976, 1, "1", 25)])
        self.assertEqual(reader.mode, "hit")
        self.assertEqual(list(table.program.states("1", 2)), [(0, "1"), (1, "1"), (0, "")])
        self.assertEqual(replay(table, "1", 30976)[0].mode, "read")

    def test_generated_zero(self):
        reader, events, _, _ = replay(example("0"), "1", 129281)
        self.assertEqual([(e.phase, e.label) for e in events if e.label in ("1", "0", "empty")],
                         [(0, "1"), (1, "0"), (0, "empty")])
        self.assertEqual((events[-1].tick, reader.mode), (129280, "dead"))
        reader.feed([], [])
        self.assertEqual(reader.mode, "dead")

    def test_stop_bounds(self):
        with self.assertRaises(ValueError):
            replay(example(), "00", 0)
        with self.assertRaises(ValueError):
            replay(example(), "1", -1)
        with self.assertRaises(ValueError):
            Table(Program(("",)), 1)
        with self.assertRaises(ValueError):
            example().seed("x")
        self.assertEqual(replay(example(), "1", 256)[1], [])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for a second replay")
    def test_native(self):
        reader, _, used, n = replay(example(), "1", 30977, verify=True)
        self.assertNotEqual(used, "python")
        self.assertEqual((reader.mode, n), ("hit", 244))

    @unittest.skipUnless(shutil.which("lake") and
                         Path(".lake/build/lib/lean/Rule30/OneClock.olean").is_file(),
                         "build the library for a Lean cross-check")
    def test_lean_rows(self):
        table = example()
        row = encode(table.program, "1")
        right = row.start+len(row.data)
        x = int(row.data, 2)
        device = Device(table)
        for _ in range(table.period):
            x = evolve(x)
        data, answers = [], []
        for _ in range(table.period, 30977, 2):
            y = evolve(x)
            if device.uses_row():
                data.extend([format(v >> right, "b")[::-1] for v in (x, y)])
                device.feed(bits(x >> right), bits(y >> right))
                answers.append(f"{device.mode} {device.meter.count}")
            else:
                data.append(".")
                device.feed([], [])
            x = evolve(y)
        self.assertEqual(answers[-1], "hit 25")
        out = subprocess.run(["lake", "env", "lean", "--run", "tests/OneReplay.lean"],
                             input="\n".join(data)+"\n", text=True, capture_output=True)
        self.assertEqual(out.returncode, 0, out.stderr+out.stdout[-200:])
        self.assertEqual(out.stdout.splitlines(), answers)


if __name__ == "__main__":
    unittest.main()
