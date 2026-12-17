"""Compare the external chart with autonomous 22-tick returns."""

import unittest
from pathlib import Path

from research.compass_queue.flare.compass_queue_flare import bit
from research.coupler.wicket.coupler_wicket import mounted
from research.general.orbits.orbits import sample

MODIFIED = 0x61c84bfe6e9b4b03080049a8f0c0af288fab3a5382c4d9d70b7f88a


def chart():
    source = Path(__file__).resolve().parents[1]/"Rule30"/"CouplerCompactWitness.lean"
    return [int(line.split("=>")[1], 16) for line in source.read_text().splitlines()
            if line.startswith("  | ") and "=> 0x" in line]


def restored(x, y, size):
    return next((i for i in range(size) if ((x ^ y) >> i) & 1), size)


def bound(v, n):
    """Keep the full western state and admit both eastern inputs at each tick."""
    mask = (1 << n) - 1
    pool = {v + (j << 198) for j in range(1 << (n-198))}
    for t in range(22):
        low = int(bit(1+39*t))
        pool = {((x*2+low) ^ (x | (x >> 1))) & mask
                for u in pool for x in (u, u+(1 << n))}
    return max(restored(v, y, 198) for y in pool)


class RimTests(unittest.TestCase):
    def test_width(self):
        rows = chart()
        self.assertEqual(len(rows), 23)
        for p, results in [(0, [198, 198, 192, 192, 191]),
                           (11, [198, 198, 197, 197, 196])]:
            self.assertEqual([bound(rows[p] % (1 << 198), n)
                              for n in range(198, 203)], results)

    def test_open_strip(self):
        rows = chart()
        for t, (x, y) in enumerate(zip(rows, rows[1:])):
            w = x + ((0x1048b2 >> t & 1) << 199)
            self.assertEqual(((w*2 + int(bit(1+39*t))) ^ (w | w >> 1))
                             % (1 << 199), y)
        self.assertEqual(rows[0], rows[-1])

    def test_autonomous(self):
        rows = chart()
        self.assertEqual((MODIFIED ^ rows[0]) % (1 << 198), 127 << 191)
        for seed, width in ((rows[0]+(2 << 198), 191),
                            (rows[11]+(14 << 198), 196), (MODIFIED, 197)):
            for tail in ("0", "1", "10010"):
                patch = f"{seed:0220b}"[::-1]
                row = mounted(patch[4:], right=tail)
                _, data = sample(row, [(t, row.start-143, 143+198) for t in (0, 11, 22)])
                self.assertTrue(all(w[143:147] == "0101" for w in data))
                self.assertEqual(data[0][:143], data[2][:143])
                self.assertEqual(restored(seed, int(data[2][143:][::-1], 2), 198), width)
