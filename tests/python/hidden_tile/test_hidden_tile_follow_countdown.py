"""Cross-check the stationary Rule 30 countdown, including its idle branch."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_countdown import install, replay
from research.hidden_tile.follow.hidden_tile_follow_countdown_proof import lean


class Countdown(unittest.TestCase):
    def test_certificates(self):
        self.assertEqual((REPO_ROOT / "Rule30/HiddenFollowCountdownCheck.lean").read_text(), lean())

    def test_placement(self):
        base = install(0, 0, "00", "00")
        self.assertEqual((base.start, len(base.left), len(base.right)), (161, 40596, 26))
        self.assertEqual(len(base.data), 127755*2+11595+1193+156)
        def changes(*args):
            row = install(*args)
            self.assertEqual((row.start, row.left, row.right), (base.start, base.left, base.right))
            return {i for i, (a, b) in enumerate(zip(row.data, base.data, strict=True)) if a != b}
        pa = changes(1, 0, "00", "00")
        pb = changes(0, 1, "00", "00")
        u = changes(0, 0, "10", "00")
        v = changes(0, 0, "00", "10")
        w = changes(0, 0, "01", "01")
        self.assertEqual((len(pa), len(pb)), (2, 3))
        self.assertTrue(u and v and w)
        self.assertTrue(max(w) < 127755 <= min(u | v))
        self.assertTrue(u.isdisjoint(v))
        self.assertEqual(changes(1, 1, "11", "11"), pa | pb | u | v | w)
        with self.assertRaises(ValueError):
            install(1, 1, "10", "1")

    def test_absolute_phases(self):
        for n in (0, 1, 26, 27):
            row = install(1, 0, "1"*n, "0"*n, align=True)
            self.assertEqual((row.start, (row.start+len(row.data)) % 26), (161, 1))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_activation(self):
        for a, b in product(range(2), repeat=2):
            r = replay(a, b, follow=9)
            self.assertEqual(r.hit, 38722 if a and b else None)
            self.assertEqual(r.beats, "0"*16+str(a & b))
            self.assertEqual(r.follow, "1"*9 if a and b else "")
        changed = replay(1, 1, flip=True, follow=9)
        self.assertEqual((changed.hit, changed.follow), (38722, "0"*9))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_computed_delay(self):
        for x, t, k in (("1", 413638, 173), ("0", 416026, 174)):
            result = replay(1, 1, x, "1")
            self.assertEqual((result.hit, result.beats, result.follow), (t, "0"*k+"1", "111"))


if __name__ == "__main__":
    unittest.main()
