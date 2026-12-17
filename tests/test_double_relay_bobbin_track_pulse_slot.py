from itertools import product
import unittest

from research.double_relay_bobbin_track.pulse_slot.double_relay_bobbin_track_pulse_slot import (
    BLANK, LIVE, board, encode, listen, records, replay, source,
)


class PulseSlotTest(unittest.TestCase):
    def test_tags(self):
        for bits in product("01", repeat=8):
            tape = encode("".join(bits[:4]), "".join(bits[4:]))
            pairs = records(tape)
            result = source(tape)
            rank = len(tape)
            writes = []
            for a, b in pairs:
                if b:
                    writes.append((rank+4+a, BLANK if a else LIVE))
                rank += 6+6*b
            self.assertEqual(result.writes, tuple(writes))
            self.assertEqual(result.halted, (0, 1) not in pairs)

    def test_all_pairs_and_edits(self):
        for a, b, c in product(range(2), repeat=3):
            tape = encode(str(a), str(b))
            for right in ("0", "1", "11001001"):
                trial = replay(tape, edits={0: c}, right=right, extra=100)
                self.assertEqual(trial.generated, (a,))
                self.assertEqual(trial.delivered, (c,))
                self.assertEqual(trial.alarms, (496,) if b and c else ())

    def test_unknown_index(self):
        data = "00110110"
        for j, a in enumerate(data):
            tape = encode(data, "0"*j+"1"+"0"*(len(data)-j-1))
            trial = replay(tape)
            self.assertEqual(source(tape).halted, bool(trial.alarms))
            self.assertEqual(trial.alarms, (500*j+496,) if a == "1" else ())
            self.assertEqual(trial.generated, tuple(map(int, data)))
            self.assertEqual(trial.generated, trial.delivered)

    def test_rearmed(self):
        tape = encode("10110", "11110")
        x = replay(tape, extra=700)
        self.assertEqual(x.alarms, (496, 1496, 1996))
        self.assertEqual(listen(x.column), x.alarms)
        self.assertFalse(source(tape).halted)
        y = replay(tape, edits={0: 0, 1: 1, 2: 0, 4: 1}, extra=700)
        self.assertEqual(y.alarms, (996, 1996))
        self.assertEqual(x.generated, y.generated)

    def test_scalar(self):
        tape = encode("1", "1")
        x = board(tape)
        self.assertEqual((x.start, x.left, x.right), (-1999, "10", "0"))
        samples = list(x.cone(0, 2, 500))
        self.assertEqual([t for t, s in enumerate(samples) if not any(s)], [496])
        self.assertEqual(replay(tape).column, "".join(str(s[2]) for s in samples))

    def test_empty_and_malformed(self):
        self.assertEqual(replay("", extra=512).alarms, ())
        self.assertTrue(source("").halted)
        with self.assertRaises(ValueError):
            encode("0", "00")
        with self.assertRaises(ValueError):
            board("000000")
