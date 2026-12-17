from unittest import TestCase

from research.double_relay_bobbin_track.post_dovetail.double_relay_bobbin_track_post_dovetail import command
from research.double_relay_bobbin_track.solo_fence_knock_shadow.double_relay_bobbin_track_solo_fence_knock_shadow import circuit, decode, example, expand, record
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words


class ShadowTests(TestCase):
    def test_provisional(self):
        for word, queue, full, early, size in (
                ("1", "01", 335104, 3584, 7150), ("10", "1", 332160, 640, 1262)):
            q, film, t, copy, w = example(word)
            self.assertEqual((q, len(film), t, copy, w), (queue, 257, full, early, size))
            self.assertLessEqual(28 * (9 + 28) * len(film), full)
            other = example(word, "0111011", "python")[1]
            self.assertEqual(other, "".join(str(1 - int(b)) for b in film))
            self.assertEqual(expand(film, full), expand(other, full))

    def test_every_bit(self):
        for bits in words(4):
            row = Row("1" + bits, -3, left="10011")
            for rank in (0, 1, 2):
                q = 1 << (3 * rank + 1)
                tap = command(row, 1, rank, "1").tap
                film = record(row, tap, q, "python")
                end = 3 * q + 5
                _, raw = sample(row, [(t, tap + t, 2) for t in range(end)], "python")
                expected = tuple(sum(int(v[j]) << t for t, v in enumerate(raw))
                                 for j in range(2))
                self.assertEqual(expand(film, end), expected)
                self.assertEqual(decode(film),
                                 tuple("".join(v[j] for v in raw[:2 * q]) for j in range(2)))

    def test_invalid(self):
        for tape in ("", "0", "100", "0000000", "00000", "10101", "0111x"):
            with self.assertRaises(ValueError):
                decode(tape)
        with self.assertRaises(ValueError):
            record(Row("1"), 0, 1)
        with self.assertRaises(ValueError):
            expand("01111", 0)
        with self.assertRaises(ValueError):
            circuit("00100", 0, 4)
