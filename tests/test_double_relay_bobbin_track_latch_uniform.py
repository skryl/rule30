import unittest

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import replay
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import reports
from research.double_relay_bobbin_track.latch_uniform.double_relay_bobbin_track_latch_uniform import CORRECTION, PAYLOAD, retained, witness


class UniformTests(unittest.TestCase):
    def test_nine_matching_residues(self):
        case = witness(47)
        self.assertEqual((case.width, case.block, case.copies, case.stride), (64, 23, 1, 13800))
        for live, ones in ((True, (23, 128)), (False, (151,))):
            word = case.word(live)
            self.assertEqual(len(word), 320)
            self.assertEqual(tuple(i for i, b in enumerate(word) if b == "1"), ones)
            dates, tapes = zip(*retained(word, case.stride, 8))
            self.assertEqual(tuple(d % 47 for d in dates), (0,)+(41,)*8)
            self.assertEqual(tapes[1:], (tapes[1],)*8)
            self.assertEqual(tapes[1], "0000100000000100000010000000" if live else "10000000")
            self.assertEqual(tuple(reports(dates)), () if live else tuple(range(2, 9)))

    def test_powers_and_return(self):
        for modulus in (1, 3, 7, 11, 19, 35, 47, 64, 81, 91):
            case = witness(modulus, 20000)
            self.assertGreater(case.stride, 20000)
            self.assertEqual(case.stride % 920, 0)
            self.assertEqual(pow(2, 3*case.stride, modulus), pow(2, 24*case.block, modulus))
            left, right = [tuple(retained(case.word(b), case.stride, 2)) for b in (True, False)]
            for (a, _), (b, _) in zip(left, right):
                self.assertEqual(a % modulus, b % modulus)
            self.assertEqual(body(left[1][1])-body(right[1][1]), 14*CORRECTION)

    def test_independent_clock(self):
        for word in ("0", "00000", "00100"):
            sample = list(retained(word, 92, 4))
            self.assertEqual([d for d, _ in sample],
                             [p.launch for p in clock(PAYLOAD, word, 368)][::92])
            self.assertEqual(sample[-1][1], replay(PAYLOAD, word, 368).tape)


if __name__ == "__main__":
    unittest.main()
