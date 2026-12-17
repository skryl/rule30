import unittest

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.conjoin.tag_relay_apex_conjoin import LABELS, MESSAGES, SPIN_CLOCK, controls, supply


class Pulse(unittest.TestCase):
    def test_both(self):
        face, edges = controls(6)
        for i in range(3):
            m = MESSAGES[LABELS[6][5+i]]
            z, width, _ = _certificate(int(face[::-1], 2) | (m << 369), 407, edges[:112])
            self.assertGreaterEqual(width, 239)
            z = (z | (1 << 217)) & ~(1 << 218)
            for _ in range(3):
                z ^= (z >> 1) | (z >> 2)
            self.assertEqual((z >> 213) & 3, 1)
            q = (z | (1 << 214)) & ((1 << 233)-1)
            z, width, _ = _certificate(q, 233, edges[115:])
            self.assertGreaterEqual(width, WIDTHS[9])
            self.assertEqual(z % (1 << WIDTHS[9]), PHASES[9])

    def test_one_column(self):
        future = "01110101001"
        s = preload(future, 16, SPIN_CLOCK, "python")+word(SPIN, 23)
        west = supply(6, s, "python")
        for bit in (0, 1):
            m = MESSAGES[LABELS[6][5+bit]]
            x = Row(west+word(m, 38), 116-len(west), right="11001")
            for early in (0, 1):
                for late in (0, 1):
                    p = bit ^ early
                    target = (0 if p else 2) if late else p
                    i = LABELS[7][5+target]
                    flips = [(t, 76) for t, b in ((112, early), (115, late)) if b]
                    windows = [(112, 76, 2), (115, 75, 2), (276, -len(future), len(future)+WIDTHS[i])]
                    _, (u, v, z) = sample(x, windows, "python", flips=flips)
                    self.assertEqual((u, v), (str(bit)+"0", str(p)+"0"))
                    self.assertEqual(z, future+word(PHASES[i], WIDTHS[i]))


if __name__ == "__main__":
    unittest.main()
