from itertools import product
import unittest

from research.track.brake.track_brake import pitch, place
from research.track.fork.track_fork_masks import derive
from research.track.fork.track_fork import MASKS, board, pack, probes, replay, switch
from research.track.signal.track_signal import encode


class ForkTests(unittest.TestCase):
    def test_masks(self):
        self.assertEqual(derive(), MASKS)

    def test_literal(self):
        w, d = "0000100000", 1
        for payload in ("1", "11"):
            a, b = board("0"*len(w), d, payload), board(w, d, payload)
            self.assertEqual(len(a.data), 12*pitch(d+1)*len(w))
            self.assertEqual({j for j, (u, v) in enumerate(zip(a.data, b.data)) if u != v},
                             {place(d+1, 4, 2), place(d+1, 4, 3)})
        first, second = board(w, d, "1"), board(w, d, "11")
        changed = {j for j, (u, v) in enumerate(zip(first.data, second.data)) if u != v}
        self.assertTrue(changed)
        for j in changed:
            lane, pos = divmod(j, pitch(d+1))
            self.assertEqual(lane % 12, 3)
            self.assertEqual((lane//12) % 4, 0)
            self.assertLess(pos, pitch(d+1)-40-2*switch(d))

    def test_all_short_words(self):
        for n, d in ((1, 0), (2, 1), (3, 0), (4, 2), (5, 0)):
            for w in map("".join, product("01", repeat=n)):
                for payload in ("1", "11"):
                    rows = replay(w, d, payload=payload, backend="python")
                    v = w[::2**(d+1)]
                    self.assertEqual(rows[-3].tape, encode(v))
                    self.assertEqual(len(rows[-2].tape), 12*len(v)+8*(len(payload)-1)*v.count("1"))
                    self.assertEqual(rows[-1].tape, encode(v[1::2].replace("1", payload)))

    def test_program(self):
        w, d = "0000100000", 1
        a, b = (replay(w, d, payload=p, backend="python") for p in ("1", "11"))
        self.assertEqual(a[:-2], b[:-2])
        self.assertEqual([z.tick for z in b], [51, 135, 219, 303, 387, 407, 427])
        self.assertEqual([len(z.tape) for z in b], [80, 120, 40, 60, 24, 44, 16])
        self.assertEqual((a[-1].pops, b[-1].pops), (360, 368))
        self.assertEqual((a[-1].tape, b[-1].tape), (encode("1"), encode("11")))

    def test_separate_outputs(self):
        actual, reset, cases = probes("0000100000", 1, 1, backend="python")
        self.assertEqual(actual, ("11000", "10110", "11001"))
        self.assertEqual(reset, "00000")
        self.assertEqual(cases, {"00": "00000", "01": "00001", "10": "11000", "11": "11001"})

    def test_mixed(self):
        v = "111001101"
        w = "".join(a+"0111111" for a in v)
        rows = replay(w, 3, backend="python")
        self.assertEqual(rows[-1].tape, encode(v[2::4].replace("1", "11")))

    def test_invalid(self):
        for w, d in (("", 0), ("100", 1), ("1001", 1), ("1", -1)):
            with self.assertRaises(ValueError):
                replay(w, d)
        with self.assertRaises(ValueError):
            board("110", 0, "01")
        with self.assertRaises(ValueError):
            probes("110", 0, 0)
        with self.assertRaises(ValueError):
            pack([])


if __name__ == "__main__":
    unittest.main()
