import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.braid.tag_relay_apex_braid import tick
from research.tag_relay_apex.conjoin.tag_relay_apex_conjoin import (
    EDIT, LABELS, MESSAGES, OPENING, OUTPUT, PAIRS, SPINS, WORDS, board,
    controls, dictionary, replay,
)


def landed(k, value, width):
    face, trace = controls(k)
    z, w, _ = _certificate(int(face[::-1], 2) | value << len(face), len(face)+width, trace)
    base = next(i for i in range(16) if w >= WIDTHS[i] and z % (1 << WIDTHS[i]) == PHASES[i])
    return base if k < 0 else (base + SPINS[k]) % 16


class Conjoin(unittest.TestCase):
    def test_adjacent_sites(self):
        self.assertEqual(len(controls(-1)[1]), OPENING)
        ref = board("00", 0, backend="python")
        for n, pair in enumerate(PAIRS):
            x = board(pair, 0, backend="python")
            diff = {j for j, (a, b) in enumerate(zip(ref.data, x.data), x.start) if a != b}
            self.assertEqual(diff, {110+i for i, a in enumerate(pair) if a == "1"})
            self.assertEqual(landed(-1, int(x.data[-8:][::-1], 2), 8), LABELS[0][n+1])

    def test_direct_tables(self):
        for k, labels in enumerate(LABELS):
            outcomes = [landed(k, m, 38) for m in MESSAGES]
            for i, bits in zip(labels, WORDS):
                for n in range(k):
                    bits = tick(bits, n)
                raw = word(MESSAGES[i] & 255, 8)
                self.assertEqual(dictionary(k)[raw], bits)
                self.assertEqual(raw[7], (bits or "0")[0])
                b = word(MESSAGES[outcomes[i]] & 255, 8)
                self.assertEqual(dictionary((k+1) % 10)[b], tick(bits, k))
        for i, j in ((4, 2), (2, 4)):
            self.assertEqual(landed(8, MESSAGES[LABELS[8][i]] ^ 128, 38), LABELS[9][j])

    def test_exhaustion(self):
        for p in PAIRS:
            bits = "010"+p[0]+"0000"+p[1]
            for n in range(80):
                self.assertEqual(bits == "", n >= 22 and p == "11")
                bits = tick(bits, n)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_reread(self):
        r = replay("11", 9, future="011010")
        s = replay("11", 9, flip=True, future="011010")
        self.assertEqual(r.queues[8], "1001000")
        self.assertEqual(s.queues[:9], r.queues[:9])
        self.assertEqual((r.queues[9], s.queues[9]), ("0010000", "001000"))
        self.assertEqual((r.times[8]+16922, 165), EDIT)
        self.assertEqual(OUTPUT, (376109, -884))


if __name__ == "__main__":
    unittest.main()
