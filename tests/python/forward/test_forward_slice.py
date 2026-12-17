"""Direct samples, stationary folds and source-state agreement for Queue."""
import unittest

from research.forward.slice import forward_slice as lens
from research.compass_queue.overview.compass_queue import encode, header
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class ForwardSlice(unittest.TestCase):
    def compare(self, rules, word, depth, paths=("paced", "zero", "edge"), verify=False):
        program = Program(rules)
        row = encode(program, word)
        payload = header(program)
        reference = None
        runs = {}
        for path in paths:
            reader, events = lens.observe(row, len(rules), len(payload), depth, path,
                                          profile=payload if path == "zero" else None)
            if verify:
                lens.verify(row, program, word, reader, events)
            states = program.states(word, len(events))
            for j, event in enumerate(events):
                phase, tape = next(states)
                self.assertEqual((event.phase, event.value, event.switch),
                                 (phase, int(tape[0]) if tape else None, j == len(word)))
                for mark in range(len(rules)):
                    self.assertEqual(event.hit(mark), phase == mark and tape.startswith("1"))
                self.assertEqual(event.hit(None), not tape)
            signatures = [(e.depths, e.pair, e.phase, e.value, e.switch) for e in events]
            if reference is not None:
                self.assertEqual(signatures, reference)
            reference = signatures
            runs[path] = reader, events
        return runs

    def test_generated_heads(self):
        runs = self.compare(("1", "0"), "1", 48)
        paced, events = runs["paced"]
        self.assertEqual([e.pair for e in events], [(0, 1), (0, 0), (1, 0), (1, 1)])
        self.assertEqual([e.value for e in events], [1, 1, 0, None])
        self.assertEqual([e.end for e in events], [23808, 163072, 621824, 5340416])
        self.assertEqual(len(paced.log), 98)
        self.assertEqual([len(runs[p][0].log) for p in ("zero", "edge")], [44, 49])
        t, site = -1, 4
        counts = {}
        for u, j, _ in paced.log:
            self.assertLess(t, u)
            self.assertLessEqual(site, j)
            self.assertLessEqual(j-site, u-t)
            t, site = u, j
            k = 5+u-j
            counts[k] = counts.get(k, 0)+1
        self.assertLessEqual(max(counts.values()), 3)

    def test_geometric(self):
        runs = self.compare(("1",), "1", 19, ("paced", "geometric", "zero"))
        y, events = runs["geometric"]
        self.assertEqual(events[0].end, 2**21)
        for t, i, _ in y.log:
            self.assertEqual(i, 3+t-((t//2).bit_length()-1))

    def test_mixed(self):
        for rules in (("1",), ("",), ("0", ""), ("1", ""), ("", "1"), ("10",)):
            for word in words(2):
                self.compare(rules, word, 32)

    def test_marked_empty_entry(self):
        reader, records = self.compare(("1", ""), "1", 34)["paced"]
        self.assertTrue(records[1].hit(1))
        self.assertTrue(records[1].switch)
        self.assertTrue(records[2].hit(None))
        cut = self.compare(("1", ""), "1", records[1].depths[1]-1)["paced"][1]
        self.assertEqual(records[:1], cut)
        self.assertTrue(reader.log)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native runs")
    def test_physical_orbit(self):
        self.compare(("1", "0"), "1", 48, verify=True)
        self.compare(("1", ""), "11", 34, verify=True)
        self.compare(("1",), "1", 19, ("geometric",), verify=True)

    def test_rejects_invalid(self):
        row = encode(Program(("1",)), "1")
        for path in ("unsupported", "zero"):
            with self.assertRaises(ValueError):
                lens.observe(row, 1, 2, 3, path)
        with self.assertRaises(ValueError):
            lens.observe(row, 3, 2, 3)
        with self.assertRaises(ValueError):
            lens.observe(row, 1, 2, 2)
        with self.assertRaises(ValueError):
            lens.Station(3, (0, 2))
