from unittest import TestCase

from research.double_relay_bobbin_track.solo_fence_knock.double_relay_bobbin_track_solo_fence_knock import assemble, listen, replay
from research.double_relay_bobbin_track.solo_fence_pair.double_relay_bobbin_track_solo_fence_pair import generated


class KnockTests(TestCase):
    def test_raw(self):
        for east, bits in (("", "00110"), ("0011", "01111"), ("1100100", "10101")):
            b = assemble(east, ((10, 7), (23, 6), (10, 8), (12, 5), (21, 20)))
            clean, answers = replay(b, backend="python")
            self.assertEqual(answers, tuple(zip((23, 58, 84, 106, 167), map(int, bits))))
            self.assertEqual(replay(b), (clean, answers))
            for cut in range(len(clean) + 1):
                self.assertEqual(listen(clean, cut),
                                 tuple(p for p in answers if p[0] >= cut + 5))
            for n, (r, bit) in enumerate(answers):
                edited, readings = replay(b, n)
                self.assertEqual(edited[:r], clean[:r])
                self.assertEqual(readings, answers[:n] + ((r, 1 - bit),))

    def test_generated(self):
        for word, receipt, trace in (("1", 7159, "010001"), ("10", 1271, "111000")):
            q, _, _, b = generated(word, announce=True)
            clean, answers = replay(b)
            self.assertEqual(clean[receipt - 5:receipt + 1], trace)
            self.assertEqual(answers, ((receipt, int(q[0])),))
            changed, data = replay(b, 0)
            self.assertEqual(changed[:receipt], clean[:receipt])
            self.assertEqual(data, ((receipt, 1 - int(q[0])),))

    def test_start(self):
        b = assemble("1", ((1, 5), (1, 5)), "0010101")
        self.assertEqual(len(replay(b)[1]), 2)
        with self.assertRaises(ValueError):
            assemble("1", ((2, 4),))
        with self.assertRaises(ValueError):
            replay(b, 2)
        with self.assertRaises(ValueError):
            listen("000", -1)
