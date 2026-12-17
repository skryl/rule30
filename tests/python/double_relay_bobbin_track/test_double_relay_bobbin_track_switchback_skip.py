import itertools
import os
import unittest

from research.double_relay_bobbin_track.switchback_skip.double_relay_bobbin_track_switchback_skip import (
    ENTRY, ORIGIN, RAW, ROTATE, TICK, TURN, anchors, board, check, fork,
    packed, past, replay,
)


class SkipTests(unittest.TestCase):
    def test_program(self):
        check()
        self.assertEqual(ENTRY, {0: 9, 3: 3, 6: 0})
        self.assertEqual(len(ROTATE), 29)
        for x in TURN:
            self.assertEqual(TURN[TURN[TURN[x]]], x)
        self.assertEqual(tuple(past("10")), tuple(past("01")))
        self.assertEqual((packed("10") ^ packed("01")) % 2**8774, 0)

    def test_announcement(self):
        for waits in ((0,)*8, range(8), (4, 0, 5, 9, 23, 89, 0, 0)):
            dates = tuple(anchors(waits))
            for answers in itertools.product(range(2), repeat=len(dates)):
                mode = 3*answers[0]
                itinerary, hits = [], []
                for t, ans in zip(dates, answers):
                    label = ENTRY[mode]
                    if label == 9:
                        mode = 6
                        continue
                    v = label//3
                    hits.extend((t+fork.START[v], t+fork.START[v]+fork.DISTANCE[v]))
                    itinerary.append((t+fork.START[v], v, t+fork.DUE[v], fork.SITES[v]))
                    mode = 3*ans
                self.assertEqual(fork.decode(hits), tuple(itinerary))
            for i, t in enumerate(dates[:-1]):
                early = t+fork.DUE[1]
                late = dates[i+1]+fork.DUE[0]
                self.assertEqual(late-early, 147220+66441*waits[i+1])

    def test_wrong_arguments(self):
        for bad in ((-1,), (False,), (0.1,)):
            with self.assertRaises(ValueError):
                tuple(anchors(bad))
        with self.assertRaises(ValueError):
            board("11", (0, 1))

    @unittest.skipUnless(os.environ.get("TRACK_SKIP_FULL"), "long physical replays")
    def test_generated_cell(self):
        rows = [board(raw, (0, 0)) for raw in RAW]
        self.assertEqual(rows[0].start, rows[1].start)
        self.assertEqual(rows[0].data[:-29], rows[1].data[:-29])
        self.assertNotEqual(rows[0].data[-29:], rows[1].data[-29:])
        for raw, flip in itertools.product(RAW, (False, True)):
            trial = replay(raw, flip=flip)
            v = int(raw[1]) ^ int(flip)
            self.assertEqual(trial.contacts[0], (TICK, ORIGIN+224, v))
            self.assertEqual(trial.contacts[1][:2], ((301625, -1660), (154405, -1638))[v])
            self.assertEqual(trial.hits, ((268638, 290760), (79609, 100563, 226851, 247805))[v])
            self.assertEqual(trial.through, 329094)

    @unittest.skipUnless(os.environ.get("TRACK_SKIP_FULL"), "long physical replays")
    def test_rotations(self):
        for raw, flip in itertools.product(RAW, (False, True)):
            trial = replay(raw, (0, 1, 0), flip=flip)
            v = int(raw[1]) ^ int(flip)
            self.assertEqual(trial.contacts[1][:2], ((368066, -1660), (154405, -1638))[v])
            self.assertEqual(trial.hits[:2], ((335079, 357201), (79609, 100563))[v])


if __name__ == "__main__":
    unittest.main()
