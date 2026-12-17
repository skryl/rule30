from pathlib import Path
from re import search
from unittest import TestCase

from research.moving_reel.exterior.moving_reel_exterior import background, phases, profile, tick, west
from research.moving_reel.loop.moving_reel_loop import COMMAND
from research.hidden_tile.holly.hidden_tile_holly import word


class MovingReelExterior(TestCase):
    def test_profile(self):
        text = (Path(__file__).parents[3]/"Rule30"/"MovingReelFabric.lean").read_text()
        patch, _ = profile()
        for name, digits in zip(("fabric", "weft", "apron"), (*phases(), patch)):
            pattern = rf"def {name} : Nat := 0x([a-f0-9]+)"
            self.assertEqual(int(search(pattern, text).group(1), 16), int(digits[::-1], 2))

    def test_phase(self):
        a, b = phases()
        self.assertEqual(tick(b), a[-1334:]+a[:-1334])
        for j in range(9346):
            self.assertEqual(background(j), background(j-9346))
            self.assertEqual(background(j), b[(j+444) % 9346])

    def test_steady(self):
        target = west("", 5000, "python")
        self.assertEqual(west("0000", 5000, "python"), target)
        self.assertEqual(target[-22:], word(COMMAND[0], 22))
        self.assertEqual(west("01001111", 5000, "python")[:400], target[:400])
