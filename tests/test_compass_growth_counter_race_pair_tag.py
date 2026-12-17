import unittest

from research.compass_growth.counter_race_pair_tag.compass_growth_counter_race_pair_tag import (
    PROGRAM, TAILS, encode, first_suffix, observe, parse, replay, tape, wire,
)


class TestPairTag(unittest.TestCase):
    def test_common_field(self):
        for n in (0, 1, 3):
            rows = [encode(tape(n, end)) for end in TAILS]
            self.assertEqual(len({(r.left, r.right, r.start, len(r.data)) for r in rows}), 1)
            _, cold, hot = rows
            self.assertEqual([cold.start+j for j, (a, b) in enumerate(zip(cold.data, hot.data))
                              if a != b], [wire(n)])
            self.assertEqual((cold[wire(n)], hot[wire(n)]), (0, 1))

    def test_commands(self):
        for n in (0, 1, 3):
            first = first_suffix(n)
            for end, empty, column, alarm in (
                ("0", first+1, first+13, first+17),
                ("1", first+2, first+24, first+28),
                ("11", None, None, None),
            ):
                word = tape(n, end)
                self.assertEqual(parse(word), (n, end))
                run = replay(n, end, 12, "python")
                out = run.physical
                self.assertEqual((run.empty, out.vacancy, out.column, out.alarm),
                                 (empty, empty, column, alarm))
                for k, ((p, q), r) in enumerate(zip(PROGRAM.states(word, len(out.readings)),
                                                   out.readings)):
                    self.assertEqual(r.tick, 9+11*(k//3)+k % 3)
                    if not q:
                        self.assertEqual(r.tick, empty)
                        break
                    self.assertEqual((r.phase, r.head), (p, q[0]))
                if end == "1":
                    self.assertEqual(run.writes, ((first, "1"),))
                if end == "11":
                    self.assertEqual(run.writes[:24], tuple((first+11*i+d, w)
                                                           for i in range(12)
                                                           for d, w in ((0, "1"), (2, "11"))))

    def test_pending(self):
        for lap in (0, 2, 99):
            run = replay(0, "11", laps=lap+2, erase=lap)
            live = replay(0, "11", laps=lap+2)
            u = first_suffix(0)+11*lap+1
            self.assertEqual(run.edit, (u, 9))
            self.assertEqual((run.empty, run.physical.column, run.physical.alarm),
                             (u+10, u+12, u+16))
            original = {r.tick: r for r in live.physical.readings}
            edited = {r.tick: r for r in run.physical.readings}
            self.assertEqual(original[u-1], edited[u-1])
            self.assertEqual([j+6 for j, (a, b) in enumerate(
                zip(original[u].cells, edited[u].cells)) if a != b], [9])
            self.assertEqual((original[u].head, edited[u].head), ("1", "1"))
            self.assertEqual((original[u+1].head, edited[u+1].head), ("1", "0"))
            self.assertNotIn((u+1, "11"), run.writes)
            self.assertIn((u+1, "11"), live.writes)
        # The five-site theorem is restricted to the ordinary inputs.
        self.assertEqual(replay(0, "11", erase=2).physical.vacancy, 322)

    def test_insertion(self):
        for n in (0, 1):
            for j in (10, 11):
                run = replay(n, "1", 25, insert=j)
                self.assertEqual(run.edit, (first_suffix(n), j))
                self.assertEqual((run.empty, run.physical.column, run.physical.alarm),
                                 (None, None, None))
                self.assertGreaterEqual(len(run.writes), 50)

    def test_cones(self):
        for end in TAILS:
            row = encode(tape(0, end))
            m = first_suffix(0)
            for edit in (None, (m+1, 9), (m, 11)):
                p = observe(row, m+60, "python", edit)
                q = observe(row, m+60, "auto", edit)
                self.assertEqual(p[1:], q[1:])

    def test_inputs(self):
        for w in ("", "0", "0101", "010"*26, "011"*26+"1", "010"*26+"10"):
            with self.assertRaises(ValueError):
                encode(w)
        for n, end in ((-1, "0"), (0, ""), (1, "01")):
            with self.assertRaises(ValueError):
                tape(n, end)
        for end, opts in (("1", {"erase": 3}), ("11", {"insert": 10}),
                          ("1", {"insert": 9}), ("0", {"laps": 0})):
            with self.assertRaises(ValueError):
                replay(0, end, **opts)


if __name__ == "__main__":
    unittest.main()
