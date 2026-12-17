import unittest

from research.flare.repeat.flare_repeat import clocks, read, row, sample, tap


class Repeat(unittest.TestCase):
    def test_real_taps(self):
        for active in (False, True):
            self.assertEqual([tap(active, j) for j in (1, 2)], [21, 20])
            for j in (1, 2):
                dt = 2**j
                _, (a, b) = sample(row(active), [(0, 9, 20), (dt, 9+dt, 20)], "auto")
                self.assertEqual(max(i+9 for i in range(20) if a[i] != b[i]),
                                 tap(active, j))

    def test_contacts(self):
        for backend in ("python", "auto"):
            self.assertEqual(read(False, backend)[1], ["1", "00", "0", "0"])
            self.assertEqual(read(True, backend)[1], ["0", "11", "1", "1"])

    def test_report(self):
        self.assertEqual(clocks(row(False), 512), (None, None))
        self.assertEqual(clocks(row(True), 71), (None, None))
        self.assertEqual(clocks(row(True), 73), (72, 73))

    def test_vetoes(self):
        for flip in ((0, 21), (6, 26), (6, 27), (9, 23), (9, 29)):
            self.assertEqual(clocks(row(True), 512, flip=flip), (None, None))
