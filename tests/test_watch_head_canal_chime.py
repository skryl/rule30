"""Cross-check Chime using ordinary Rule 30 updates and exact closure."""
import unittest

from research.watch_head_canal.chime.watch_head_canal_chime import (
    FLAG, NEGATIVE, POSITIVE, WORDS, Result, raw, replay, verify_safe, SITES, TAPS,
)
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step


def taps(seed, tick):
    row, origin = load(seed, tick + max(TAPS) + 1)
    for _ in range(tick):
        row = step(row)
    return "".join(str((row >> (origin + i + tick)) & 1) for i in TAPS)


class ChimeTests(unittest.TestCase):
    def test_issue(self):
        raw()
        self.assertEqual(SITES, (201, 200, 198, 195))
        self.assertEqual(taps(POSITIVE, 0), "0001")
        self.assertEqual(taps(POSITIVE, 170), FLAG)
        self.assertEqual(replay(), Result(88, 1161, 1168, 1169, None))

    def test_assignments(self):
        verify_safe()
        locks = (
            1079, 1183, 1079, 1092, 962, 806, None, 806,
            1326, 1027, 806, 806, 806, 806, 1027, 988,
        )
        for w, lock in zip(WORDS, locks, strict=True):
            with self.subTest(word=w):
                r = replay(w)
                if lock is None:
                    self.assertEqual(w, FLAG)
                    self.assertEqual(r, replay())
                else:
                    self.assertEqual(r[1:], (None, None, None, lock))
        with self.assertRaises(ValueError):
            replay(FLAG, initial=NEGATIVE)

    def test_later_and_controls(self):
        for site, lock in ((212, 1027), (210, 806)):
            self.assertEqual(replay(later=site)[1:], (None, None, None, lock))
        damage = POSITIVE ^ (1 << 39)
        for z, lock in ((NEGATIVE, 130), (damage, 221)):
            self.assertEqual(replay(initial=z)[1:], (None, None, None, lock))
        self.assertEqual(replay(initial=POSITIVE ^ (1 << 40)), replay())
        self.assertEqual(taps(damage, 170), FLAG)
        self.assertEqual(taps(NEGATIVE, 112), FLAG)
        for t in (9, 11, 112):
            self.assertEqual(taps(POSITIVE, t), FLAG)


if __name__ == "__main__":
    unittest.main()
