"""Unclocked readout and genuine interventions in the Heddle loop."""
import random
import unittest
from itertools import product

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import (
    CODES, LANE, answers, board, certify, install, replay,
)


class Heddle(unittest.TestCase):
    def test_masks(self):
        self.assertEqual(certify(), (16, 13, 12, 15, 14, 15, 12, 13, 10, 10, 11))

    def test_raw_orbits(self):
        rng = random.Random(96)
        for width in (0, 1, 4, 7, 55, 128):
            for tail in ("0", "1", "10010"):
                x = install("".join(rng.choices("01", k=width)), tail)
                history = replay(x, 200)
                actual = list(x.cone(-4, 5, 200))
                self.assertEqual(history.column, "".join(str(w[6]) for w in actual))
                self.assertEqual(history.raw, "".join(str(w[7]) for w in actual))
                self.assertEqual(history.register, "".join(
                    str(w[4+LANE[t % 11]]) for t, w in enumerate(actual)))
                self.assertEqual(history.decoded, tuple(
                    (t, actual[t][6]) for t in range(11, 201, 11)))
                # Cold start at an unknown phase. Once eight samples have
                # arrived, the answer dates and values must still agree.
                for t in range(11):
                    self.assertEqual(
                        [(t+j, b) for j, b in answers(history.column[t:]) if j >= 8],
                        [(j, b) for j, b in history.decoded if j >= t+8])

    def test_literal_inputs_and_two_round_circuits(self):
        for mode, code in enumerate(CODES):
            for tail in ("0", "1011"):
                ref = board(mode, 0, 0, 0, right=tail)
                for a, b, c in product((0, 1), repeat=3):
                    x = board(mode, a, b, c, right=tail)
                    self.assertEqual([j for j in range(-147, 70) if ref[j] != x[j]],
                                     [j for j, v in zip(code.inputs, (a, b, c)) if v])
                    out = code.table >> (a + 2*b) & 1
                    y = replay(x, 55)
                    self.assertEqual(y.decoded[:2], ((11, out), (22, out | (c ^ code.inverted))))
                    for u in (0, 1):
                        z = replay(x, 55, edit=(1, u))
                        self.assertEqual(z.column[:11], y.column[:11])
                        self.assertEqual(z.decoded[:2], ((11, u), (22, u | (c ^ code.inverted))))
                        if u == out:
                            self.assertEqual(z, y)

    def test_live_edits_at_arbitrary_returns(self):
        for x in (install(), install("010111", "111"), install("1001", "01101")):
            plain = replay(x, 500)
            for t, a in plain.decoded:
                if t+2 > 500:
                    break
                y = replay(x, 500, edit=(t//11, 1-a))
                self.assertEqual(y.column[:t], plain.column[:t])
                self.assertEqual(y.raw[:t+1], plain.raw[:t+1])
                self.assertNotEqual(y.raw[t+1], plain.raw[t+1])
                j = t + 1 + int(plain.raw[t])
                self.assertNotEqual(y.column[j], plain.column[j])
                self.assertEqual([k for k, _ in plain.decoded], [k for k, _ in y.decoded])

    def test_markers_and_invalid_data(self):
        self.assertEqual(answers("1101"), ((3, 1),))
        self.assertEqual(answers("100010000"), ((8, 0),))
        with self.assertRaises(ValueError):
            board(7, 0, 0, 0)
        with self.assertRaises(ValueError):
            board(0, 0, 2, 0)
        with self.assertRaises(ValueError):
            replay(install(), -1)
        with self.assertRaises(ValueError):
            replay(install(), 11, edit=(2, 0))


if __name__ == "__main__":
    unittest.main()
