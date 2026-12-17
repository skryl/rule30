import unittest

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import (
    PROGRAM, block, encode, observe, parse, pulse, raw, replay, tape, watch,
)
from research.general.orbits.orbits import sample


class TestPairTagShift(unittest.TestCase):
    def test_install(self):
        west = {}
        for n in (0, 1, 2):
            base = encode(tape(n))
            for k in (None, *range(n+1)):
                word = tape(n, k)
                self.assertEqual(parse(word), (n, k))
                self.assertEqual(word.count("1"), 2*block(n))
                board = encode(word)
                self.assertEqual((board.start, len(board.data), board.left, board.right),
                                 (base.start, len(base.data), base.left, base.right))
                self.assertEqual(board.data[-board.start:], base.data[-base.start:])
                sample_sites = "".join(str(board[i]) for i in range(-3000, 0))
                self.assertEqual(west.setdefault(k, sample_sites), sample_sites)
                start = board.start-160
                width = len(board.data)+320
                _, (full,) = sample(raw(word), [(97, start, width)])
                self.assertEqual(full, "".join(str(board[start+j]) for j in range(width)))

    def test_clock_and_direct_table(self):
        for n, k in ((0, None), (0, 0), (1, 0), (1, 1), (2, None), (2, 1)):
            trial = replay(n, k, laps=71, backend="python")
            trace = trial.trace
            last = trace.first if trace.first is not None else len(trace.rows)-1
            for t, cells in enumerate(trace.rows[:last+1]):
                self.assertEqual(pulse(cells), {0: 1, 1: 2}.get(t % 11, 0))
                self.assertEqual(observe(cells)[2], t == trace.first)
            for i, ((p, q), r) in enumerate(zip(
                    PROGRAM.states(tape(n, k), len(trace.reads)), trace.reads)):
                self.assertEqual((p, r.tick), (i % 4, 11*(i//2)+i % 2))
                self.assertEqual(r.empty, not q)
                if q:
                    self.assertEqual(q[0], r.head)
                    self.assertNotEqual(q[0], trace.rows[r.tick][5])
            self.assertEqual(trace.first, 44*block(n) if k is None else None)

    def test_all_dying_reads_are_fifo(self):
        for n in (0, 1, 3):
            run = replay(n)
            b = block(n)
            self.assertEqual(len(run.consumed), 8*b)
            self.assertEqual(run.writes, tuple((22*j, "10") for j in range(2*b)))
            self.assertEqual(tuple(origin for _, _, origin in run.consumed[:4*b]),
                             tuple((-1, i) for i in range(4*b)))
            self.assertEqual(tuple(origin for _, _, origin in run.consumed[4*b:]),
                             tuple((22*j, k) for j in range(2*b) for k in (0, 1)))

    def test_same_head_write_and_return(self):
        for n in (0, 1, 2):
            a = replay(n)
            b = replay(n, n)
            t = 22*block(n)
            self.assertEqual(b.consumed[4*block(n)+1], (t+1, "1", (0, 0)))
            self.assertEqual(b.consumed[4*block(n)+2], (t+11, "0", (0, 1)))
            self.assertIn((t+1, "10"), b.writes)
            for r in (a, b):
                self.assertEqual(r.trace.rows[t+1][5], r.trace.rows[t+1][7])
                self.assertNotEqual(r.trace.rows[t+1][7], r.trace.rows[t+2][8])
            for k in (None, n):
                row = encode(tape(n, k))
                _, (v,) = sample(row, [(t+1, 10, 1)])
                _, (u,) = sample(row, [(t+2, 11, 1)], flip=(t+1, 10))
                self.assertEqual(v, u)

    def test_one_site_switch_and_generated_zero(self):
        for n in (0, 1, 2):
            old = replay(n)
            for k in range(n+1):
                t = 22*block(k)+2
                live = replay(n, k)
                drop = replay(n, k, remove=True)
                add = replay(n, insert=block(k))
                self.assertEqual(drop.removed, (0, 1) if k == n else (-1, 4*block(k)+2))
                self.assertEqual(drop.edits, ((t, 11),))
                self.assertEqual(add.edits, drop.edits)
                self.assertEqual(drop.trace.rows[:t], live.trace.rows[:t])
                self.assertEqual(add.trace.rows[:t], old.trace.rows[:t])
                self.assertEqual(drop.trace.rows[t:], old.trace.rows[t:])
                self.assertEqual(add.trace.rows[t:], live.trace.rows[t:])
                self.assertIsNone(add.empty)
                self.assertEqual(drop.empty, 44*block(n))
                window = (t, -250, 601)
                _, (u,) = sample(encode(tape(n)), [window])
                _, (v,) = sample(encode(tape(n, k)), [window])
                self.assertEqual([j-250 for j, (x, y) in enumerate(zip(u, v)) if x != y], [11])

    def test_rescue_every_phase_zero_write(self):
        for j in range(2*block(0)):
            trial = replay(0, insert=j, laps=55)
            t = 22*j+2
            self.assertEqual(trial.trace.rows[t][-1], "1")
            self.assertIsNone(trial.trace.first)
            self.assertEqual(trial.consumed[4*j+2], (t+9, "0", (-2, 0)))
            self.assertEqual("".join(x[1] for x in trial.consumed[4*j+2:4*j+42]), "01"*20)

    def test_backends_and_invalid_words(self):
        z = encode(tape(0, 0))
        self.assertEqual(watch(z, 700, "python", ((244, 11),))[1:],
                         watch(z, 700, "auto", ((244, 11),))[1:])
        for word in ("", "0", "10", "10"*23, "10"*22+"00", "000"+"10"*22):
            with self.assertRaises(ValueError):
                encode(word)
        for options in ({"marker": 1}, {"insert": -1}, {"insert": 22}, {"remove": True},
                        {"marker": 0, "insert": 1}, {"laps": -1}):
            with self.assertRaises(ValueError):
                replay(0, **options)


if __name__ == "__main__":
    unittest.main()
