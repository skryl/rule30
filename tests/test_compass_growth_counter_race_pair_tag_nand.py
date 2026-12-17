import unittest

from research.compass_growth.counter_race_pair_tag.compass_growth_counter_race_pair_tag import encode as base, tape as plain
from research.compass_growth.counter_race_pair_tag_nand.compass_growth_counter_race_pair_tag_nand import (
    PAIRS, PROGRAM, encode, first_suffix, observe, parse, replay, tape, wire,
)
from research.general.orbits.orbits import sample


class TestPairTagNand(unittest.TestCase):
    def test_independent_inputs(self):
        for n in (0, 1, 3):
            rows = {p: encode(tape(n, p)) for p in PAIRS}
            self.assertEqual(len({(z.start, len(z.data), z.left, z.right) for z in rows.values()}), 1)
            self.assertEqual(rows["10"], base(plain(n, "1")))
            self.assertEqual(rows["11"], base(plain(n, "11")))
            for x in "01":
                a, b = rows[x+"0"], rows[x+"1"]
                self.assertEqual([a.start+i for i, (u, v) in enumerate(zip(a.data, b.data))
                                  if u != v], [wire(n)])
            for y in "01":
                a, b = rows["0"+y], rows["1"+y]
                self.assertEqual(a.data[-a.start:], b.data[-b.start:])
                self.assertNotEqual(a.data[:-a.start:], b.data[:-b.start])

    def test_raw_contacts(self):
        for n in (0, 2):
            t = first_suffix(n)
            rows = {}
            for pair in PAIRS:
                x, y = map(int, pair)
                z = encode(tape(n, pair))
                _, (a, b, c) = sample(z, ((t+i, -32, 66) for i in range(3)))
                rows[pair] = a
                self.assertEqual((int(a[40]), int("1" in a[42:44])), (x, y))
                self.assertEqual(b[41:43], f"{1-x}{1-y}")
                self.assertEqual(c[40:42], f"{x}{1-x*y}")
            for y in "01":
                self.assertEqual([i-32 for i, (a, b) in enumerate(
                    zip(rows["0"+y], rows["1"+y])) if a != b], [8])

    def test_command_by_command(self):
        for n in (0, 1, 2):
            t = first_suffix(n)
            for pair, empty, column, spatial in (
                ("00", t+2, t+13, t+17), ("01", t+13, t+13, t+17),
                ("10", t+11, t+24, t+28), ("11", None, None, None),
            ):
                word = tape(n, pair)
                self.assertEqual(len(word), 78*(n+1)+2)
                self.assertEqual(parse(word), (n, pair))
                run = replay(n, pair, 29, "python")
                trace = run.trace
                self.assertEqual((run.empty, trace.first, trace.column, trace.spatial),
                                 (empty, empty, column, spatial))
                for i, (state, read) in enumerate(zip(PROGRAM.states(word, len(trace.reads)),
                                                      trace.reads)):
                    p, q = state
                    self.assertEqual(read.tick, 9+11*(i//3)+i % 3)
                    self.assertEqual(read.phase, p)
                    if read.tick >= t:
                        self.assertEqual(read.decoded, q)
                    if not q:
                        self.assertEqual(read.tick, empty)
                        break
                    self.assertEqual(read.head, q[0])

    def test_writes(self):
        t = first_suffix(0)
        self.assertEqual(replay(0, "00").writes, ())
        self.assertEqual(replay(0, "10").writes, ((t, "0"),))
        self.assertEqual(replay(0, "01").writes, ((t+1, "11"), (t+11, "0")))
        live = replay(0, "11", 100)
        self.assertEqual(live.writes[:200], tuple((t+11*j+k, w)
                                                  for j in range(100)
                                                  for k, w in enumerate(("0", "11"))))

    def test_change_first_of_generated_pair(self):
        for p, pin in (("11", None), ("10", 10), ("10", 11)):
            live = replay(0, p, 104, raise_y=pin)
            self.assertIsNone(live.trace.first)
            old = {r.tick: r for r in live.trace.reads}
            for j in (0, 1, 5, 100):
                t = first_suffix(0)+11*j
                run = replay(0, p, drop=j, raise_y=pin)
                self.assertEqual((run.trace.first, run.trace.column, run.trace.spatial),
                                 (t+13, t+13, t+17))
                new = {r.tick: r for r in run.trace.reads}
                self.assertEqual([6+k for k, (a, b) in enumerate(zip(old[t].cells, new[t].cells))
                                  if a != b], [8])
                self.assertEqual([new[t+i].decoded for i in (0, 1, 2, 11, 12, 13)],
                                 ["01", "1", "11", "1", "0", ""])
                self.assertEqual(run.writes[-2:], ((t+1, "11"), (t+11, "0")))
                self.assertEqual((new[t+11].cells[2], new[t+12].cells[2]), ("1", "0"))

    def test_last_write_control(self):
        z = encode(tape(0, "01"))
        t = first_suffix(0)+11
        a = observe(z, t+10, "python")
        b = observe(z, t+10, "python", ((t, 8),))
        for at in (t, t+1):
            u = next(r for r in a.reads if r.tick == at)
            v = next(r for r in b.reads if r.tick == at)
            self.assertEqual((u.cells[2], v.cells[2]), ("1", "0") if at == t else ("0", "1"))
            self.assertEqual((u.head, v.head), (u.cells[2], v.cells[2]))

    def test_cones_and_failures(self):
        z = encode(tape(0, "10"))
        t = first_suffix(0)
        flips = ((t, 10), (t+22, 8))
        self.assertEqual(observe(z, t+50, "python", flips)[1:],
                         observe(z, t+50, "auto", flips)[1:])
        for w in ("", "001", "001"*26, "000"*26+"10", "001"*26+"111"):
            with self.assertRaises(ValueError):
                encode(w)
        for p, opts in (("01", {"drop": 0}), ("00", {"raise_y": 10}),
                        ("11", {"drop": -1}), ("10", {"raise_y": 9}), ("10", {"laps": 0})):
            with self.assertRaises(ValueError):
                replay(0, p, **opts)


if __name__ == "__main__":
    unittest.main()
