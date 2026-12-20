"""Check three generated heads, the conditional toggle and the fifth operand."""

from itertools import product
import unittest

from research.general.lamp_stop import (
    octave_rank as rank,
    octave_rank_next as fourth,
    octave_rank_replay as live,
    octave_rank_routed as fifth,
)


class Rank(unittest.TestCase):
    def test_certificates(self):
        for module, count in ((rank, 16), (fourth, 32), (fifth, 64)):
            self.assertEqual(module.lean(), module.CHECK.read_text())
            self.assertEqual(len(list(module.live())), count)

    def test_control(self):
        for a, b, c, d, v in product((0, 1), repeat=5):
            bits = f"{a}{b}{c}{d}{v}"
            for flip in (None, "head", "rank", "toggle", "fifth"):
                e = a ^ (flip == "head")
                count = e+b+c
                r = live.local(bits, flip=flip)
                self.assertEqual(r.heads, bits[:3])
                self.assertEqual(r.compact, "1"*count+"0"*(3-count))
                self.assertEqual((r.fourth, r.fifth), (d, v))
                toggled = d ^ int(count != 0)
                answer = v ^ ((b ^ d) if c else int(not e or b))
                if flip == "rank":
                    toggled ^= int(not (a or (b and c)))
                    answer ^= int(count == 0)
                if flip == "toggle":
                    answer ^= int(not b and not c and (not a or d))
                if flip == "fifth":
                    answer ^= 1
                self.assertEqual((r.toggled, r.routed), (toggled, answer))

    @unittest.skipUnless(live.EXE.is_file(), "build orbit_fast")
    def test_full_orbit(self):
        for a, flip in ((0, None), (1, None), (1, "head")):
            r = live.whole(live.short(a), flip=flip)
            self.assertEqual(r.tick, 421406)
            self.assertEqual(r.heads, f"{a}11")
            self.assertEqual(r.compact, f"11{a ^ int(flip is not None)}")
            self.assertEqual((r.fourth, r.fifth, r.toggled, r.routed), (1, 0, 0, 0))
        with self.assertRaises(ValueError):
            live.whole([(2, True)])


if __name__ == "__main__":
    unittest.main()
