import unittest

from research.queue_dial.solo.queue_dial_solo import CARE, GUARD, MASKS, PINS, alarm, encode, replay, tape, votes
from research.queue_dial.tri.queue_dial_tri import source


class DialSoloTest(unittest.TestCase):
    def test_inputs(self):
        for m in MASKS:
            z = encode(m)
            self.assertEqual(source(m).tape, tape(m))
            self.assertEqual(z & 15, 8)
            self.assertEqual(z >> 64, 0x6BE)
        self.assertEqual(len({encode(m) for m in MASKS}), 8)
        with self.assertRaises(ValueError):
            encode("a00")

    def test_alarm(self):
        self.assertEqual(len(GUARD), 16)
        for guard, label in GUARD.items():
            for m in MASKS:
                a, b, c = map(int, m)
                z = guard | (1-a) << PINS[0] | (1-b) << PINS[1] | c << PINS[2]
                self.assertEqual(GUARD[z & CARE], label)
                self.assertEqual(votes(z), m)
                self.assertEqual(alarm(z), m.count("1") >= 2)

    def test_full_row(self):
        for m in MASKS:
            replay(m)
        self.assertEqual(replay("110", "python", 50), "python")
