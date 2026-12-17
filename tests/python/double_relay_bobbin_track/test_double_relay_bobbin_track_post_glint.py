"""Checks against ordinary finite-cone Rule 30, including the intermediate edit."""
from itertools import product
import unittest

from research.double_relay_bobbin_track.post_glint.double_relay_bobbin_track_post_glint import (
    MASK,
    QUIET,
    SITES,
    alarm,
    background,
    certificate,
    generated,
    hits,
    load,
    replay,
    ring,
    switches,
)
from research.general.rule30.rule30 import Row


def edited_cone(row, ticks, block):
    """Run through tick 11, change one physical bit, and resume."""
    before = hits(row, 10)
    t = ticks - 11
    y = list(list(row.cone(-t, 9 + t, 11))[-1])
    j = 24 + 28 * block + t
    if j < len(y):
        y[j] ^= 1
    return before + [11 + s for s in hits(Row("".join(map(str, y)), -t), t)]


class Glint(unittest.TestCase):
    def repeated(self, events, d, ticks):
        self.assertEqual(events[0], d)
        for r in range(d, ticks + 1):
            end = 2 * r + 27 - d
            if end > ticks:
                break
            self.assertTrue(any(r <= t <= end for t in events), (r, end, events))

    def test_background(self):
        x = switches("000000")
        self.assertEqual(replay(load(""), 3000), [])
        for t, y in enumerate(x.cone(-35, 42, 40)):
            self.assertEqual(y, tuple(background(j, t) for j in range(-35, 43)))
        self.assertEqual(replay(x, 3000), [])
        self.assertEqual({ring(i) & MASK for i in range(14)}, QUIET)
        for w in range(1024):
            obs = {i: (w >> i) & 1 for i in SITES}
            self.assertEqual(alarm(obs), (w & MASK) not in QUIET)

    def test_direct(self):
        for n in range(12):
            x = load("0" * n + "1", suffix="10110001101100100100")
            y = replay(x, 275)
            self.assertEqual(y, hits(x, 275))
            self.repeated(y, 5 + 7 * n, 275)
            a = 14 + 7 * n
            for t, row in enumerate(x.cone(a - 78, a, 78)):
                self.assertNotEqual(row[78 - t], background(a - t, t))
                if t < 78:
                    self.assertEqual(row[77 - t], 0)

    def test_generated_gate_and_intervention(self):
        for n in (0, 1, 3):
            for active in ("01", "10", "11"):
                for suffix in ("", "11" * 25, "01101001" * 10):
                    row = switches("00" * n + active, suffix=suffix)
                    b = int(active != "11")
                    self.assertEqual(generated(row, n), b)
                    first = 26 + 28 * n
                    raw = replay(row, 210)
                    changed = replay(row, 210, n)
                    self.assertEqual(raw, hits(row, 210))
                    self.assertEqual(changed, edited_cone(row, 210, n))
                    self.repeated(raw, first + 7 * b, 210)
                    self.repeated(changed, first + 7 * (1 - b), 210)

    def test_every_short_stream(self):
        for bits in map("".join, product("01", repeat=8)):
            row = switches(bits)
            events = replay(row, 240)
            if "1" in bits:
                n = bits.index("1") // 2
                b = int(bits[2 * n:2 * n + 2] != "11")
                self.repeated(events, 26 + 28 * n + 7 * b, 240)
            else:
                self.assertEqual(events, [])
            for n in range(4):
                self.assertEqual(generated(row, n), int(bits[2 * n:2 * n + 2] != "11"))

    def test_inject(self):
        row = switches("")
        for n in (0, 1, 6, 20):
            self.repeated(replay(row, 1200, n), 26 + 28 * n, 1200)

    def test_certificate(self):
        sizes, table, phases = certificate()
        self.assertEqual(sizes, [288, 119, 71, 46, 29, 21, 18, 17, 16, 15, 14])
        self.assertEqual(phases, 0xD922D063F093ED962F063F1932D862F053F)
        for t in range(14):
            self.assertEqual((table >> (8 * ring(t))) & 255, 11 + 16 * t)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            switches("1")
        with self.assertRaises(ValueError):
            switches("00", "1")
        with self.assertRaises(ValueError):
            load("000", "11")
        with self.assertRaises(ValueError):
            replay(switches("10"), 4, -1)


if __name__ == "__main__":
    unittest.main()
