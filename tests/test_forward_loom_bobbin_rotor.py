import unittest

from research.forward_loom_bobbin.rotor.forward_loom_bobbin_rotor import (
    BACK, BODY, DATES, FRONT, INPUTS, LINK, MIDDLE, SOURCE, X, Y,
    cut, daughter, phases, replay, seed, tape, tiles,
)


class RotorTests(unittest.TestCase):
    def test_raw(self):
        self.assertEqual(BODY, tape(0, 0))
        self.assertEqual(BODY, daughter(0, 0))
        for n in (0, 1, 2, 7, 31):
            w = seed(n)
            self.assertEqual(len(w), 125+170*n)
            a = list(SOURCE.states(w, 680))
            self.assertEqual(a[0], a[170])
            self.assertEqual(a[:510], a[170:680])
            self.assertEqual(''.join(v[0] for _, v in a[:170]), BODY+LINK)
            self.assertEqual(''.join(str(p) for p, v in a[:170] if v[0] == '1'),
                             FRONT+MIDDLE+BACK)

    def test_feedback(self):
        path = list(cut())
        self.assertEqual([t for t, _ in path], [136, 258, 376, 499, 624, 747, 861, 986])
        self.assertEqual(path[0][1], path[-1][1])
        self.assertEqual(''.join(str(q) for _, (q, _) in path), "31442113")
        choices = list(tiles())
        for a, b, x, y in choices:
            self.assertEqual(phases(a, x), (b[4:]+b[:4], x))
            self.assertEqual(phases(b[4:]+b[:4], y), (a[3:]+a[:3], y))
        word = tuple(d for i in (0, 3, 6, 2, 5) for w in choices[i][2:] for d in w)
        self.assertEqual(word, path[0][1].ones)

    def test_switches(self):
        for x, y in INPUTS:
            w = tape(x, y)
            self.assertEqual(len(w), 125)
            self.assertEqual(w[105:110], (X, Y)[x])
            self.assertEqual(w[115:120], (X, Y)[y])
            a = list(SOURCE.states(w, 170))
            for i, b in ((106+x, x), (116+y, y)):
                self.assertEqual(a[i][1][0], '1')
                self.assertEqual(a[i+1][1], a[i][1][1:]+(Y, X)[b])
            self.assertEqual(a[-1][1], daughter(x, y))
            self.assertEqual(a[-1][1][57:62], (Y, X)[x])
            self.assertEqual(a[-1][1][67:72], (Y, X)[y])

    def test_all_truth_tables(self):
        runs = [replay(x, y) for x, y in INPUTS]
        self.assertEqual([r.empty for r in runs], [None, None, None, 15195])
        self.assertEqual([r.reason for r in runs], [
            "active return", "phase 4, no residue 3", "fixed or two-sweep cycle", "empty"])
        for i, _ in enumerate(DATES):
            self.assertEqual(''.join(r.samples[i] for r in runs), f'{i:04b}')


if __name__ == '__main__':
    unittest.main()
