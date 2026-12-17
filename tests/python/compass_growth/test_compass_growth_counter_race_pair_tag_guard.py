import unittest

from research.compass_growth.counter_race_pair_tag.compass_growth_counter_race_pair_tag import encode, first_suffix, tape
from research.compass_growth.counter_race_pair_tag_guard.compass_growth_counter_race_pair_tag_guard import detect, observe, replay


class TestPairTagGuard(unittest.TestCase):
    def test_local_guards(self):
        for pattern, allowed in (("11100", (True, False)), ("00111", (False, True))):
            for western in "01":
                for middle in "01":
                    raw = western+"0000"+middle+"0"+pattern+"0"
                    self.assertEqual(detect(raw), (allowed[0] and western == "1") or
                                     (allowed[1] and middle == "1"))
        self.assertTrue(detect("0001010000000"))

    def test_ordinary(self):
        for n in (0, 1, 3):
            t = first_suffix(n)
            for tail, when in (("0", t+1), ("1", t+2), ("11", None)):
                run = replay(n, tail, 15, "python")
                self.assertEqual((run.empty, run.trace.first, run.trace.five), (when,)*3)
                self.assertEqual(run.edits, ())
                if tail == "1":
                    self.assertEqual(run.writes, ((t, "1"),))

    def test_early_five(self):
        run = replay(0, "11", erase=2)
        self.assertEqual((run.trace.five, run.trace.first, run.empty), (322, 328, 328))
        self.assertEqual(run.edits, ((318, 9),))

    def test_all_controls(self):
        for n in (0, 1):
            t = first_suffix(n)
            for tail, insert in (("11", None), ("1", 10), ("1", 11)):
                live = replay(n, tail, 105, insert=insert)
                self.assertIsNone(live.trace.first)
                previous = {r.tick: r for r in live.trace.readings}
                for j in (0, 2, 100):
                    run = replay(n, tail, insert=insert, erase=j)
                    u = t+11*j+1
                    self.assertEqual(run.edits, (() if insert is None else ((t, insert),))+
                                     ((u, 9),))
                    self.assertEqual(run.trace.first, u+10)
                    self.assertEqual(run.empty, u+10)
                    self.assertEqual(run.writes, live.writes[:2*j+1])
                    current = {r.tick: r for r in run.trace.readings}
                    self.assertEqual(current[u-1], previous[u-1])
                    self.assertEqual(current[u].head, previous[u].head)
                    self.assertEqual(current[u].cells[2:5], "010")
                    self.assertEqual(previous[u].cells[2:5], "000")
                    self.assertEqual((current[u+1].head, previous[u+1].head), ("0", "1"))

    def test_double_cone(self):
        row = encode(tape(0, "1"))
        t = first_suffix(0)
        for i in (10, 11):
            changes = ((t, i), (t+45, 9))
            a = observe(row, t+90, "python", changes)
            b = observe(row, t+90, "auto", changes)
            self.assertEqual(a[1:], b[1:])

    def test_invalid(self):
        for tail, kwargs in (("0", {"insert": 10}), ("1", {"insert": 9}),
                             ("1", {"erase": 1}), ("11", {"erase": -1}),
                             ("11", {"insert": 11}), ("11", {"laps": 0})):
            with self.assertRaises(ValueError):
                replay(0, tail, **kwargs)


if __name__ == "__main__":
    unittest.main()
