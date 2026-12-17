import unittest
from pathlib import Path

from research.compass_queue.flare.compass_queue_flare import bit
from research.coupler.wicket.coupler_wicket import mounted
from research.general.orbits.orbits import sample


def chart():
    source = Path(__file__).resolve().parents[3]/"Rule30"/"CouplerCompactWitness.lean"
    return [int(line.split("=>")[1], 16) for line in source.read_text().splitlines()
            if line.startswith("  | ") and "=> 0x" in line]


class CompactTests(unittest.TestCase):
    def test_strip(self):
        rows = chart()
        self.assertEqual(len(rows), 23)
        self.assertEqual(rows[-1], rows[0])
        self.assertEqual(rows[0] % 16, 10)
        self.assertEqual(rows[11] % 16, 10)
        for t, (x, y) in enumerate(zip(rows, rows[1:])):
            c = int(bit(1+39*t))
            self.assertTrue(c or x % 2 == int(bit(2+39*t)))
            nxt = (2*x+c) ^ (x | (x >> 1))
            self.assertEqual((nxt ^ y) % (1 << 198), 0)

    def test_open_cones(self):
        rows = chart()
        patch = f"{rows[0]:0199b}"[::-1][:198]
        for tail in ("0", "1", "010011"):
            x = mounted(patch[4:], right=tail)
            _, state = sample(x, [(t, x.start, 198-t) for t in range(188)])
            for t, row in enumerate(state):
                self.assertEqual(int(row[::-1], 2), rows[t%22] % (1 << (198-t)))
            self.assertTrue(all(row[3] == "1" for row in state[::11]))
