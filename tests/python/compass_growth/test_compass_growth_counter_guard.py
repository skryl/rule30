import unittest
from unittest.mock import patch

from research.compass_growth.counter_guard.compass_growth_counter_guard import State, pack, phase, prepare, profile, raw, unpack
from research.two_ray.overview.two_ray import distances, snapshot


class GuardTests(unittest.TestCase):
    def test_universal_phase(self):
        for i in range(13):
            d = distances(i+1)[-1]
            a = phase(i)
            b = phase(i+1)
            self.assertIn(b, (a, a+(1 << i)))
            self.assertEqual(snapshot(b+d, i+1) >> d, 0)
            for j in distances(i):
                self.assertEqual(snapshot(b+j, i+1) >> j & 1, 0)

    def test_complete_history_inversion(self):
        for d in range(80):
            rows = profile(d)
            self.assertEqual(rows[0], "1"+"0"*d)
            self.assertEqual(rows[-1], "1"*(d+1))
            for before, after in zip(rows, rows[1:]):
                x = list(map(int, before+"0"))
                self.assertEqual(after[1:], "".join(
                    str(x[j-1] ^ (x[j] | x[j+1])) for j in range(1, d+1)))
        for n, d in enumerate(distances(13), 1):
            x = snapshot((1 << n)-1-d, n)
            self.assertEqual(raw(int(f"{x:0{d+1}b}"[::-1], 2), d), profile(d))
        for d, w, hit in ((43, 2, False), (39, 2, True), (39, 4, False)):
            self.assertEqual(any(r.startswith("0"+"1"*w) for r in profile(d)), hit)

    def test_decisions_one_common_launch(self):
        table = (("decX", 0, 1), ("halt",))
        c = State(0, 2, 0)
        word = pack(table, c, 2)
        self.assertEqual(unpack(word), (table, c, 2, False))
        with patch.object(State, "step", side_effect=AssertionError("consulted source")):
            schedule = prepare(word)
            visits = list(schedule.replay())
        self.assertEqual(len(visits), 3)
        self.assertEqual([v.arrival-schedule.offset for v in visits], [36, 39, 43])
        for v in visits:
            self.assertEqual(v.tick-v.site, v.arrival)
            self.assertEqual(v.gate.state, c)
            c = c.step(table)
            self.assertEqual(v.gate.target, c)
            self.assertNotEqual(v.gate.target.pc, v.alternate.target.pc)
            self.assertEqual(v.original[:-1], v.altered[:-1])
            self.assertEqual(v.original[-1][0], "0")
            self.assertEqual(v.altered[-1][0], "1")

    def test_selected_uniform_word(self):
        for axis in "XY":
            table = (("dec"+axis, 0, 0),)
            for n in range(4):
                for active in (0, 1):
                    c = State(0, active if axis == "X" else 0, active if axis == "Y" else 0)
                    schedule = prepare(pack(table, c, n, True))
                    v, = schedule.replay()
                    self.assertEqual(v.arrival, schedule.offset+schedule.pivots[-1])
                    self.assertEqual(v.original[-1][:3], "111")
                    self.assertEqual(v.altered[-1][:3], "011")
                    guard = "0"+"1"*schedule.pivots[-1]
                    self.assertFalse(any(r == guard for r in v.altered[:-1]))
                    self.assertEqual(v.altered[-1], guard)
                    self.assertIsNotNone(v.guard())
        table = (("decX", 0, 1), ("halt",))
        schedule = prepare(pack(table, State(0, 2, 0), 2, True))
        v, = schedule.replay()
        self.assertEqual(v.arrival, 75557759325085705371632)
        self.assertEqual(v.guard(), "011")

    def test_rejections(self):
        for word in ("", "0", "11", "2"):
            with self.assertRaises(ValueError):
                unpack(word)
        with self.assertRaises(ValueError):
            phase(-1)
        with self.assertRaises(ValueError):
            profile(-1)


if __name__ == "__main__":
    unittest.main()
