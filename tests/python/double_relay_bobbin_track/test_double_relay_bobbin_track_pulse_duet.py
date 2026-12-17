from itertools import product
import unittest

from research.double_relay_bobbin_track.pulse_duet.double_relay_bobbin_track_pulse_duet import BASES, RULES, board, decode, replay
from research.double_relay_bobbin_track.pulse_gap.double_relay_bobbin_track_pulse_gap import experiment


class PulseDuetTest(unittest.TestCase):
    def test_independent_inputs(self):
        baseline = board(0, 0)
        for a, b in product(range(2), repeat=2):
            x = board(a, b)
            self.assertEqual((x.left, x.right), (baseline.left, baseline.right))
            self.assertEqual([i for i in range(-40, 1344) if x[i] != baseline[i]],
                             [i for i, bit in ((12, a), (184, b)) if bit])

    def test_ordinary(self):
        for a, b in product(range(2), repeat=2):
            x = board(a, b)
            rec = replay(a, b)
            self.assertEqual(rec.column, experiment(x, 1342)[0])
            self.assertEqual(rec.pins, (a, b))
            for walk, bit in zip(rec.walks, (a, b)):
                tape = str(bit) + str(1-bit)
                for j, value in enumerate(walk.heads):
                    self.assertEqual(value, int(tape[0]))
                    tape = tape[1:] + (RULES[j] if value else "")
                self.assertEqual(tape, "10" if bit else "")
                self.assertEqual(walk.dates, (2, 42 if bit else 18, 74))
                self.assertEqual((walk.append_tick, walk.mask),
                                 (18 if bit else 50, 1-bit))
            values = list(x.cone(83, 255, 74))[-1]
            self.assertEqual(tuple(values[base+74-83] for base in BASES), (a, b))

    def test_all_contacts(self):
        for a, b, c, d in product(range(2), repeat=4):
            rec = replay(a, b, c=c, d=d)
            self.assertEqual(tuple(s.heads[2] for s in rec.walks), (a, b))
            self.assertEqual(decode(rec.column), (c, d))
            self.assertEqual(rec.generated, (1-c, int(c == d)))
            self.assertEqual(rec.completion, 1332 if a and b and c == d else 1340)
            self.assertEqual(replay(a, b, c=c, d=d, right="110101"), rec)

    def test_single_flips(self):
        for a, b in product(range(2), repeat=2):
            s = replay(a, b)
            for q in (replay(a, b, c=1-a), replay(a, b, d=1-b)):
                self.assertEqual(q.column[:75], s.column[:75])
                self.assertNotEqual(q.column[1335], s.column[1335])
