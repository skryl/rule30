import itertools
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.cascade.watch_head_cascade import Input, observe, replay, seed


def cases():
    for gap, (u, d), x, k in itertools.product((0, 1, 2), ((0, 0), (1, 1), (1, 0)),
                                                 (0, 1), (0, 1)):
        yield Input(0, gap, u, d, x, k)


class Cascade(unittest.TestCase):
    def test_chain(self):
        for c in cases():
            _, event = replay(c)
            r = c.counts.a == c.counts.b+1
            self.assertEqual(event.address, r)
            h = event.old
            expected = (h[0], h[1]-1) if r else (h[0]+1-2*c.x, h[1])
            self.assertEqual(event.new, expected)
            q = c.u == c.d and c.x and not r
            self.assertEqual(event.equal, q)
            self.assertEqual(event.write, (c.k ^ (1-q), q))

    def test_single_change_at_b(self):
        for c in cases():
            if c.gap:
                continue
            _, p = replay(c)
            _, q = replay(c, flip="b")
            self.assertEqual(p.old, q.old)
            self.assertEqual((p.address, q.address), (1, 0))
            self.assertEqual(p.new[0], p.old[0])
            self.assertEqual(q.new[1], q.old[1])
            self.assertEqual(q, replay(c, flip="control")[1])
            if c.u == c.d and c.x:
                self.assertNotEqual(p.equal, q.equal)
                self.assertNotEqual(p.write, q.write)

    def test_literal_records(self):
        for c in cases():
            if c.gap > 1:
                continue
            _, plain = replay(c)
            for i, bit in enumerate(("x", "y")):
                _, changed = replay(c, flip=bit)
                self.assertEqual(changed.new[1-i], plain.new[1-i])
                self.assertEqual(abs(changed.new[i]-plain.new[i]), 1)
                self.assertEqual(changed.equal, changed.new[0] == changed.new[1])
                if plain.equal:
                    self.assertNotEqual(changed.write, plain.write)

    def test_arbitrary_substitutions(self):
        for c in (Input(0, 0, 1, 1), Input(0, 1, 1, 0)):
            row = seed(c)
            t = c.first_time+10
            lo = row.start-t
            _, (bits,) = sample(row, [(t, lo, len(row.data)+2*t)])
            j = c.right-lo
            for x, y in itertools.product((0, 1), repeat=2):
                v = Row(bits[:j]+f"{x}{y}"+bits[j+2:], lo)
                a, b = observe(v, c.right-1024+3, 1)
                self.assertEqual((a, b), (4*c.u+1+x, 4*c.d+1-y))
                _, (trigger, write) = sample(v, [(c.second_time-t, 1024, 1),
                                                  (c.second_time+10-t, 1018, 2)])
                self.assertEqual(int(trigger), int(a != b))
                self.assertEqual(write, "11" if a == b else "00")

    def test_full_distances(self):
        # All three first writes have identical X,Y inputs and outputs.
        # Varying either length independently changes the second comparison.
        p, q, r = (Input(3-u, 1, u, d) for u, d in ((2, 2), (3, 2), (2, 1)))
        self.assertEqual(p.counts.before, q.counts.before)
        self.assertEqual(r.counts.before, q.counts.before)
        self.assertEqual([replay(z)[1].equal for z in (p, q, r)], [1, 0, 0])

    def test_same_timing_and_registers(self):
        p, q = Input(0, 0, 1, 1), Input(0, 2, 1, 1)
        self.assertEqual(p.first_time, q.first_time)
        self.assertEqual(p.second_time, q.second_time)
        self.assertEqual(p.counts.before.bits, q.counts.before.bits)
        self.assertEqual(p.counts.after.bits, q.counts.after.bits)
        self.assertNotEqual(replay(p)[1].write, replay(q)[1].write)

    def test_python(self):
        for c in (Input(0, 0, 0, 0), Input(0, 1, 0, 0)):
            self.assertEqual(replay(c)[1], replay(c, backend="python")[1])

    def test_arguments(self):
        for args in ((-1, 0, 0, 0), (1, -1, 0, 0), (0, 0, 1, 2), (0, 0, 0, 0, 2)):
            with self.assertRaises(ValueError):
                Input(*args)
        with self.assertRaises(ValueError):
            observe(Row("100"), 3, 1)
        with self.assertRaises(ValueError):
            replay(Input(0, 1, 0, 0), flip="b")
