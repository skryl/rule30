import unittest
from itertools import product

from research.general.tide import tide
from research.general.rule30.rule30 import Row


class TideTests(unittest.TestCase):
    def test_background(self):
        word = "110010100010010000010"
        self.assertEqual(''.join(map(str, (tide.plate(0, i) for i in range(21)))), word)
        x = Row("", 0, word[::-1], word)
        for t, line in enumerate(x.cone(-21, 20, 42)):
            self.assertEqual(line, tuple(tide.plate(t, j) for j in range(-21, 21)))

    def test_complete_patch(self):
        for j in range(21):
            raw = tide.install(j, '010110')
            s = tide.Word.read(raw)
            for t, actual in enumerate(raw.cone(-36, 66, 32)):
                self.assertEqual(s.t, t)
                self.assertEqual(s.j, next(i-36 for i, b in enumerate(actual)
                                           if b != tide.plate(t, i-36)))
                self.assertEqual(tuple(s.at(i) for i in range(-36, 67)), actual)
                v = s.next()
                self.assertIn(v.width-s.width, range(-22, 3))
                self.assertGreaterEqual(v.width, 1)
                s = v

    def test_handoff(self):
        for start in (1, 20, 85, 134):
            old = tide.Word.read(tide.install(start, '1110100001'))
            last, gate, gains = -1, -1, 0
            for t in range(1500):
                new = old.next()
                if old.gate:
                    self.assertEqual(new.at(old.j+1), old.nor)
                    self.assertEqual(new.width < old.width, bool(old.nor))
                    if old.nor:
                        gate = t
                if new.width < old.width:
                    last = t
                if new.width == old.width+2:
                    gains += 1
                self.assertLess(t-last, 39)
                self.assertLess(t-gate, 172)
                self.assertLessEqual(t+1+2*new.width, 2*(len('1110100001')+8)+15+20*gains)
                old = new

    def test_delay(self):
        data = tide.replay(tide.install(85, '10101'), 1024)
        self.assertEqual((data['crossing'], data['final_mark'], data['width']), (451, -104, 1226))
        self.assertEqual((data['losses'], data['gains'], data['high']), (56, 565, 37))

    def test_preparation(self):
        for n in (0, 1, 2, 5):
            self.assertEqual(tide.inverse(n), tide.prefix(n))
            t = 42*n+24
            self.assertEqual(len(tide.prefix(n)), 23*t+1)
            raw = tide.reader(n, 1, '101')
            self.assertEqual(raw.start, -1-24*t)
            self.assertEqual(raw[-1-t], 1)
            self.assertEqual(raw[t+1], 1)
            self.assertTrue(all(raw[i] == 0 for i in range(-t, t+1)))

    def test_same_path_and_three_moves(self):
        for n in (0, 1, 2, 5):
            t = 42*n+24
            rows = [tide.reader(n, b, c+'1001') for b in (0, 1) for c in '01']
            states = list(map(tide.Word.read, rows))
            for k in range(t+1):
                self.assertEqual(len({s.j for s in states}), 1)
                self.assertEqual(len({s.width for s in states}), 1)
                if k == t:
                    self.assertEqual(states[0].j, -1)
                    self.assertTrue(all(s.gate for s in states))
                    self.assertEqual([s.at(1) for s in states], [0, 0, 1, 1])
                states = [s.next() for s in states]
            self.assertEqual([s.j for s in states], [1, 2, 0, 0])
            self.assertEqual([s.at(0) for s in states], [1, 1, 0, 0])
            self.assertEqual([s.at(1) for s in states], [0, 1, 1, 1])

    def test_ordinary_pair(self):
        for n in (0, 4, 12):
            left = tide.reader(n, 0, '1010')
            right = tide.reader(n, 1, '1010')
            self.assertEqual((left.start, left.left, left.right), (right.start, right.left, right.right))
            self.assertEqual([left.start+i for i, (a, b) in enumerate(zip(left.data, right.data))
                              if a != b], [42*n+25])
            self.assertGreaterEqual(42*n+25-tide.Word.read(left).j, 2*(42*n+24)+2)

    def test_fixed_detector(self):
        for n, b, c in product((0, 1, 3), (0, 1), ('', '011000', '100100')):
            r = tide.remote(n, b, c)
            self.assertEqual(r['first'], 42*n+25+b)
            self.assertEqual(r['advance'], 1 if b else 2+int((c+'1')[0]))
            if n == 0:
                other = tide.remote(n, b, c, "python")
                self.assertEqual(r['first'], other['first'])

    def test_after_report(self):
        for b in (0, 1):
            self.assertGreater(tide.replay(tide.reader(1, b), 2048)['high'], 10)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            tide.reader(-1, 0)
        with self.assertRaises(ValueError):
            tide.reader(0, 2)
        with self.assertRaises(ValueError):
            tide.install(2, 'a')
        with self.assertRaises(ValueError):
            tide.Word.read(Row('01'))
