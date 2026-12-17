import unittest

from research.compass_bell_seven_sound.stride.compass_bell_aperture_seven_sound_stride import read_input, replay, seed
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import PACKET


PROGRAM = Program(("", "11"))


class StrideTests(unittest.TestCase):
    def compare(self, r):
        actual = [(s.phase, s.tape) for s in r.samples]
        self.assertEqual(actual, list(PROGRAM.states(r.word, len(actual) - 1)))
        for s in r.samples:
            self.assertEqual(s.head, int(s.tape[0]) if s.tape else None)
            self.assertEqual(s.writes, s.phase == 1 and s.head == 1)

    def test_no_other_input_change(self):
        for m in (1, 2, 7, 30):
            a = seed("10" * m, m)
            b = seed("10" * (m - 1) + "11", m)
            self.assertEqual(a ^ b, 1 << (533*m + 7))
            self.assertEqual(a >> (1066*m + 83), PACKET)
            self.assertEqual(a >> (533*m + 7) & 1, 0)

    def test_every_positive_sample(self):
        for m in (0, 1, 3, 6):
            r = replay("10" * m)
            self.compare(r)
            self.assertEqual(len(r.samples), 2*m + 1)
            self.assertEqual(r.samples[0].site, 0)
            self.assertEqual(r.samples[-1].time, 255 + 1677*m)
            self.assertEqual(r.local_alarm, 259 + 1677*m)
            self.assertEqual(r.alarm, 259 + 3354*m)

    def test_repeated_fresh_symbols(self):
        for m in (1, 3, 5):
            r = replay("10" * (m - 1) + "11")
            self.compare(r)
            self.assertEqual(r.samples[2*m - 1].time, 227 + 1677*m)
            self.assertEqual({s.site for s in r.samples[2*m - 1:]}, {533*m})
            self.assertGreater(sum(s.writes for s in r.samples), 100)
            self.assertIsNone(r.local_alarm)
            self.assertIsNone(r.alarm)

    def test_vary_distance_only(self):
        r = replay("1010", n=4)
        self.compare(r)
        self.assertEqual((r.samples[0].site, r.samples[-1].site), (1066, 2132))
        self.assertEqual(r.alarm - r.local_alarm, 1677*4)

    def test_last_cell_control(self):
        m = 3
        a = replay("10" * m, mode="raise")
        b = replay("101011")
        c = replay("101010")
        self.assertEqual(a.edit, (226 + 1677*m, 533*m + 6))
        self.assertEqual(a.samples[:2*m-1], c.samples[:2*m-1])
        self.assertEqual(a.samples[2*m-1:], b.samples[2*m-1:])
        self.assertIsNone(a.alarm)
        self.assertIsNone(a.local_alarm)

    def test_regenerated_pair_low(self):
        r = replay("101011", n=0, mode="pair", laps=100)
        self.assertEqual([s.tape for s in r.samples[-3:]], ["10", "0", ""])
        self.assertEqual(r.edit[1], 5)
        self.assertEqual(r.alarm, r.edit[0] + 17)

    def test_regenerated_singleton_low(self):
        r = replay("1011", n=0, mode="single", laps=100)
        self.assertEqual([s.tape for s in r.samples[-2:]], ["0", ""])
        self.assertEqual(r.edit[1], 6)
        self.assertEqual(r.alarm, r.edit[0] + 6)

    def test_restricted_language(self):
        for w in ("1", "01", "0000", "1111", "10101", "1A"):
            with self.assertRaises(ValueError):
                read_input(w)


if __name__ == "__main__":
    unittest.main()
