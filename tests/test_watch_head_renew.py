import itertools
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.renew.watch_head_renew import Input, decode, pair, replay, seed


def cases():
    for (u, d), q, k in itertools.product(((0, 0), (1, 1), (1, 0)), range(2), range(2)):
        yield Input(u, d, q, k)


class Renew(unittest.TestCase):
    def test_freely_chosen_pair(self):
        for a, b, q in itertools.product((0, 1, 2, 193), (0, 1, 2, 173), range(2)):
            row = pair(a, b, q)
            windows = [(t, row.start-t-7, len(row.data)+2*t+14) for t in range(0, 129, 8)]
            for v, (_, i, _) in zip(sample(row, windows)[1], windows):
                self.assertEqual(decode(Row(v, i)), (a, b, q))
                a, b, q = a+1-q, b+q, 1-q

    def test_same_orbit(self):
        for c in cases():
            _, z = replay(c)
            self.assertNotEqual(*z.before[:2])
            self.assertEqual(z.address, c.q)
            self.assertEqual(z.changed[1-c.q], z.before[1-c.q])
            self.assertEqual(z.changed[c.q], z.before[c.q]+1)
            self.assertEqual(z.signal, 1-c.q)
            self.assertEqual(z.equal, c.u == c.d and not c.q)
            self.assertEqual(z.write, (c.k ^ (1-z.equal), z.equal))
            self.assertEqual(z.current[0]-z.changed[0], 2+128*c.d)
            self.assertEqual(z.current[1]-z.changed[1], 2+128*c.d)
            self.assertEqual(z.equal, z.current[0] == z.current[1])

    def test_late_choice(self):
        for c in cases():
            _, z = replay(c, flip="control")
            _, plain = replay(Input(c.u, c.d, 1-c.q, c.k))
            self.assertEqual(z.before[:2], plain.before[:2])
            self.assertEqual(z.changed, plain.changed)
            self.assertEqual(z.write, plain.write)
            self.assertEqual(z.current, plain.current)

    def test_changed_record(self):
        for c in (Input(0, 0), Input(1, 1)):
            _, z = replay(c)
            for i, name in enumerate(("x", "y")):
                _, altered = replay(c, flip=name)
                self.assertNotEqual(z.changed[i], altered.changed[i])
                self.assertEqual(z.changed[1-i], altered.changed[1-i])
                self.assertEqual((z.signal, altered.signal), (1, 0))
                self.assertEqual((z.write, altered.write), ((1, 1), (0, 0)))
                self.assertIsNone(altered.current)

    def test_arbitrary_parities(self):
        for c in (Input(0, 0), Input(1, 0), Input(1, 1)):
            row = seed(c)
            lo = row.start-8
            _, (v,) = sample(row, [(8, lo, len(row.data)+16)])
            j = c.source-lo
            for a, b in itertools.product(range(2), repeat=2):
                edited = Row(v[:j]+f"{a}{b}"+v[j+2:], lo)
                u, d, _ = decode(edited)
                self.assertEqual((u, d), (128*c.u+2-a, 128*c.d+2+b))
                _, (word,) = sample(edited, [(c.finish-8, -6, 2)])
                self.assertEqual(word, "11" if u == d else "00")

    def test_lengths_independently(self):
        src = (Input(2, 2), Input(3, 2), Input(2, 1))
        a, b, d = [replay(c)[1] for c in src]
        self.assertEqual((a.signal, b.signal, d.signal), (1, 1, 1))
        self.assertEqual(a.changed[0], d.changed[0])
        self.assertEqual(a.changed[1], b.changed[1])
        self.assertEqual((a.equal, b.equal, d.equal), (1, 0, 0))

    def test_python(self):
        for q in (0, 1):
            c = Input(0, 0, q)
            for e in (None, "x", "y", "control"):
                self.assertEqual(replay(c, flip=e)[1], replay(c, flip=e, backend="python")[1])

    def test_arguments(self):
        for args in ((-1, 0), (1, -1), (1, 2), (0, 0, 2), (0, 0, 0, 2)):
            with self.assertRaises(ValueError):
                Input(*args)
        with self.assertRaises(ValueError):
            pair(-1, 0)
        with self.assertRaises(ValueError):
            decode(Row("000"))
        with self.assertRaises(ValueError):
            decode(Row("111"))
        with self.assertRaises(ValueError):
            replay(Input(0, 0), flip="p")
