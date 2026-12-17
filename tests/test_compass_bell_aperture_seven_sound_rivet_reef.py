import unittest

from research.compass_bell_seven_sound.rivet_reef.compass_bell_aperture_seven_sound_rivet_reef import Contact, board, panel, replay


class Reef(unittest.TestCase):
    def steady(self, rec, through):
        self.assertEqual(rec.contacts, tuple(Contact(t, 0, 0, 1)
                                             for t in range(0, through+1, 13)))
        self.assertEqual(rec.highs, tuple(range(4, through+1, 13)))
        self.assertEqual(rec[2:], (None,)*5)

    def released(self, rec, t, last):
        self.assertEqual(rec.contacts, tuple(Contact(i, 0, 0, 1)
                                             for i in range(0, t, 13))+(Contact(t, *last),))
        self.assertEqual(rec.highs, tuple(range(4, t, 13)))
        self.assertEqual(rec[2:], (t, t+3, t+4, t+4, t+23))

    def test_panel(self):
        for bits in ("00", "01", "10", "11"):
            for tail in ("0", "1", "1100101"):
                x = panel(bits, tail)
                a, b = map(int, bits)
                self.assertEqual((x[7], x[10]), (a, b))
                y = replay(x, 1024)
                if bits == "10":
                    self.steady(y, 1024)
                else:
                    self.released(y, 13, (1-a, (1-a)*(1-b), a ^ b))

    def test_reference(self):
        for bits in ("00", "01", "10", "11"):
            x = panel(bits)
            cone = list(x.cone(-11, 4, 48))
            y = replay(x, 48)
            self.assertEqual(y.contacts[1], Contact(13, *cone[13][13:16]))
            self.assertEqual(y.alarm, next((t for t, row in enumerate(cone)
                                            if row[8:12] == (0, 0, 1, 0)), None))
            self.assertEqual(y.vertical, next((t+4 for t in range(45) if
                                               [r[0] for r in cone[t:t+5]] == [0, 0, 1, 0, 0]), None))
            self.assertEqual(cone[23][9], cone[29][5])
            self.assertEqual(cone[29][5], int(bits == "10"))

    def test_travel(self):
        for n in range(3):
            t = 2470+1677*n
            x, y = board(n, 1), board(n, 0)
            self.assertEqual([i for i in range(-12, t) if x[i] != y[i]], [377+533*n])
            self.released(replay(x, t+90), t, (1, 1, 0))
            self.steady(replay(y, t+5000), t+5000)
            self.steady(replay(x, t+5000, (t-4, 3)), t+5000)

    def test_at_contact(self):
        x = board(1, 0)
        t = 13*111
        self.released(replay(x, t+50, (t, 2)), t, (1, 0, 1))
        self.released(replay(x, t+50, (t, 4)), t, (0, 0, 0))
        self.assertIsNone(replay(board(0, 1), 2474, (2470, 2)).alarm)


if __name__ == "__main__":
    unittest.main()
