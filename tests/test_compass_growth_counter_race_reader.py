import unittest
from itertools import islice

from research.compass_growth.counter_race_division.compass_growth_counter_race_division import encode, labels, machine, replay
from research.compass_growth.counter_race_reader.compass_growth_counter_race_reader import Timer, consume, decode, dispatch, frames, step
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class TestReader(unittest.TestCase):
    def test_table_total(self):
        for p in (0, 1, 7):
            table = machine(p)
            for pc in range(len(table)):
                for w in range(16):
                    q, d = dispatch(p, pc, w)
                    self.assertIn(q, range(len(table)))
                    self.assertIn(d, range(1, 287))
                    self.assertEqual(step(p, Timer(pc, 0), w), Timer(q, d-1))
                    ignored = 3 if pc <= p else 12
                    self.assertEqual((q, d), dispatch(p, pc, w ^ ignored))

    def test_wait(self):
        for i in (1, 2, 143, 289):
            for w in range(16):
                self.assertEqual(step(1, Timer(3, i), w), Timer(3, i-1))
        with self.assertRaises(ValueError):
            consume(0, [0]*289)

    def test_physical_stream(self):
        # A short initial wall exercises dynamic left extension as well.
        row = encode(0, 0, 2, lo=-2200)
        row = Row(row.data[-320:], -320+len(row.data)+row.start,
                  row.left[-((len(row.data)-320) % 143):]+row.left[:-((len(row.data)-320) % 143)])
        seen = list(islice(frames(row), 400))
        queries = [(t, -2, 16) for t in range(len(seen))]
        _, windows = sample(row, queries, "python")
        for (w, lit), z in zip(seen, windows):
            self.assertEqual(w, int((z[6:9]+z[15])[::-1], 2))
            self.assertEqual(lit, z[:4] == "0011")

    def test_agreement(self):
        for p, x, y in ((0, 0, 0), (1, 0, 0), (0, 3, 2), (1, 1, 1),
                        (0, 0, 2), (1, 1, 13), (1, 1, 26), (1, 1, 169)):
            z = encode(p, x, y)
            seen, first = decode(p, z)
            ref = replay(p, x, y)
            bonus, stop = labels(p)[5:7]
            self.assertEqual(seen.pc, stop if first is not None else bonus)
            self.assertEqual(first, ref.first)
            self.assertLessEqual(seen.tick, 289+286*(6*x+4*y+2))
            if first is not None:
                self.assertIn(first-seen.tick, (8, 22, 33))
            dec = [(e.tick, e.pc, e.next_pc) for e in seen.events]
            obs = [(e.tick, e.state.pc, e.result.pc) for e in ref.events if e.state.pc != bonus]
            self.assertEqual(dec, obs)
            for e, t in zip(seen.events, [d.tick for d in seen.events[1:]]+[seen.tick]):
                self.assertEqual(e.tick+e.delay, t)

    def test_blind_stream(self):
        p = 0
        z = encode(p, 0, 13)
        q, _ = decode(p, z)
        words = [w for w, _ in islice(frames(z), q.tick+1)]
        self.assertEqual(consume(p, words), q)
        valid = {e.tick for e in q.events}
        changed = [w if t in valid else w ^ 15 for t, w in enumerate(words)]
        self.assertEqual(consume(p, changed), q)
        self.assertEqual(q.events[-1].delay, 12)
        self.assertEqual(q.events[-1].word & 3, 3)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            next(frames(Row("000", -2)))
        with self.assertRaises(ValueError):
            consume(-1, [])
