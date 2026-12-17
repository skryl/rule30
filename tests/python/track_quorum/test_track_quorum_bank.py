import unittest
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import encode, header
from research.general.rule30.rule30 import Program, words
from research.track_quorum.bank.track_quorum_bank import Direct, Event, Receiver, initial, orbit, replay, sweep, update


class TestBank(unittest.TestCase):
    def test_east(self):
        for r in ("", "0", "1"):
            program = Program((r,))
            for w in words(2):
                row = encode(program, w, "python")
                bank = initial(program)
                for t, raw in enumerate(orbit(row, 96)):
                    self.assertEqual(bank, raw >> 1)
                    self.assertEqual(bank.bit_length(), len(header(program)) + 1 + t)
                    bank = update(raw & 1, bank)

    def test_diagonal(self):
        row = encode(Program(("0",)), "1", "python")
        # Independent finite light cones. The d-th pair lies at time
        # t - d and physical sites -d, 1 - d.
        steps = 48
        frames = list(row.cone(-steps, 1, steps))
        a = b = 0
        for t, frame in enumerate(frames):
            a, b = sweep(frame[-2], frame[-1], a, b, t)
            for d in range(t + 1):
                self.assertEqual((a >> d & 1, b >> d & 1),
                                 frames[t - d][steps - d:steps - d + 2])

    def test_calibrated_live(self):
        result = replay(Program(("0",)), "1", 4000)
        self.assertEqual(result, [
            (2112, Event(1, 47, 0, True, 1536)),
            (3648, Event(2, 71, None, True, None)),
        ])
        self.assertTrue(result[-1][1].accepted)
        self.assertEqual(replay(Program(("1",)), "1", 4000),
                         [(3136, Event(1, 63, 1, True, 25088))])

    def test_fresh_sample(self):
        result = replay(Program(("0",)), "1", 4000, flip=3648)
        self.assertEqual(result[-1], (3648, Event(2, 71, None, False, None)))
        self.assertFalse(result[-1][1].accepted)

    def test_direct_start(self):
        program = Program(("00",))
        row = encode(program, "1", "python")
        with patch("research.track_quorum.bank.track_quorum_bank.calibrate", side_effect=AssertionError), \
                patch("research.track_quorum.bank.track_quorum_bank.read", side_effect=AssertionError):
            device = Direct(program)
            for t, raw in enumerate(orbit(row, 36354)):
                self.assertIsNone(device.push(raw & 1))
                if t == 4096:
                    self.assertEqual(device.trial, 32768)
                if t == 32768:
                    self.assertEqual(device.pending, (36353, 3585, raw))
                if t < 36353:
                    self.assertIsNone(device.boot)
            self.assertEqual(device.boot, 147968)
            self.assertIsNone(device.master)
            self.assertIsNone(device.pending)

    def test_errors(self):
        with self.assertRaises(ValueError):
            Direct(Program(("0",)))
        with self.assertRaises(ValueError):
            Receiver(Program(("",)))
        with self.assertRaises(ValueError):
            replay(Program(("0",)), "1", 256, rounds=1)
        with self.assertRaises(ValueError):
            replay(Program(("0",)), "0", 256)
        with self.assertRaises(ValueError):
            Receiver(Program(("1",))).push(2)


if __name__ == "__main__":
    unittest.main()
