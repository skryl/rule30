"""Check synthesis, the three physical fixtures and the Lean constants."""
from dataclasses import replace
import json
from pathlib import Path
import re
import subprocess
import unittest

from research.general.feedback.feedback import states
from research.general.feedback.stationary import Template, fixtures

ROOT = Path(__file__).resolve().parents[3]


class QueueTests(unittest.TestCase):
    def test_all_samples(self):
        self.assertEqual([p.validate() for p in fixtures()], [
            dict(queue=2, samples=140, inputs=8, extra_step_failures=7),
            dict(queue=3, samples=220, inputs=16, extra_step_failures=15),
            dict(queue=4, samples=494, inputs=32, extra_step_failures=32)])
        for p, failed in zip(fixtures(), ["101", "1011", "10101"], strict=True):
            event = list(p.replay("0"*(p.n+1), extra=1))[-1]
            self.assertEqual(event["observed"], failed)
            self.assertEqual(event["expected"], "0"+"1"*p.n)

    def test_single_orbit(self):
        # This cone implementation has no option to intervene or reload.
        p = fixtures()[0]
        initial = p.encode("111")
        samples = ["".join(str(row[j]) for j in p.sites)
                   for t, row in enumerate(initial.cone(0, p.sites[-1], p.horizon))
                   if t % p.stride == 0]
        self.assertEqual(samples, list(p.samples("111")))
        self.assertEqual(list(p.samples("111", 3, scalar=True)), list(p.samples("111", 3)))

    def test_response(self):
        for p in fixtures():
            for r in range(2):
                for f in range(4):
                    events = list(p.replay(str(r)+"1"*p.n, f))
                    self.assertEqual(events[1]["observed"][-1], str(1-r))
                    self.assertEqual(events[p.n]["observed"][1], str(1-r ^ (f & 1)))
                    self.assertEqual(events[p.n+1]["observed"][-1], str(r ^ (f & 1) ^ (f >> 1)))
                    self.assertEqual([e["flip_site"] for e in events if e["flip_site"] is not None],
                                     [p.sites[-1]]*(f & 1)+[p.gap]*(f >> 1))

    def test_data_placement_and_lean(self):
        source = (ROOT/"Rule30/FixedQueue.lean").read_text()
        for p, name in zip(fixtures(), ["two", "three", "four"], strict=True):
            decl = re.search(r"def "+name+r" : Layout := ⟨(\d+), (\d+), (\d+), (\d+),\s*"
                             r"0x([0-9a-f]+), (\d+)⟩", source)
            self.assertIsNotNone(decl)
            self.assertEqual(tuple(map(int, decl.groups()[:4])), (p.n, p.gap, p.stride, p.steps))
            base = int(decl[5], 16)
            separation = int(decl[6])
            self.assertEqual(separation, p.separation if p.second else 0)
            for bits in states(p.n):
                row = p.encode(bits)
                self.assertEqual(row.start, -p.horizon)
                mask = sum(int(b) << (p.horizon+j) for b, j in zip(bits, p.sites, strict=True))
                if separation:
                    mask |= mask << (separation+1)
                    self.assertTrue(all(row[separation+j] == 0 for j in p.sites))
                self.assertEqual(base & mask, 0)
                self.assertEqual(int(row.data[::-1], 2), base | mask)

    def test_compiler_backends(self):
        for reader, gap, stride, steps, seed in [("single", 16, 128, 6, 2), ("xor", 14, 96, 4, 1)]:
            args = [str(ROOT/"queue_synth"), "--queue", "2", "--reader", reader,
                    "--gap", str(gap), "--stride", str(stride), "--steps", str(steps),
                    "--write-tests", "2", "--seed", str(seed)]
            def run(backend):
                return Template(**json.loads(subprocess.run(args+["--backend", backend], check=True,
                                                            capture_output=True, text=True).stdout))
            result = run("auto")
            self.assertEqual(result, run("scalar"))
            self.assertEqual(result.validate()["samples"], (steps+1)*14)

    def test_invalid(self):
        p = fixtures()[0]
        with self.assertRaises(ValueError):
            replace(p, patch=p.patch.replace("x", "1", 1))
        with self.assertRaises(ValueError):
            p.encode("10")
        for option in [["--queue", "5"], ["--stride", "1"], ["--reader", "other"],
                       ["--steps", "2"], ["--gap", "0"], ["--write-tests", "9"]]:
            self.assertNotEqual(subprocess.run([str(ROOT/"queue_synth"), *option],
                                               capture_output=True).returncode, 0)
