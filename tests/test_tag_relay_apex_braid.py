import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_bobbin.overview.forward_loom_bobbin import X, Y
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.braid.tag_relay_apex_braid import (
    EAST, LABELS, MESSAGES, SPINS, WORDS, board, controls, dictionary,
    packet, replay, tick,
)


def landed(k, value, width):
    face, trace = controls(k)
    z, w, _ = _certificate(int(face[::-1], 2) | value << len(face), len(face)+width, trace)
    return next(i for i in range(16) if w >= WIDTHS[i] and z % (1 << WIDTHS[i]) == PHASES[i])


class Braid(unittest.TestCase):
    def test_aperture(self):
        self.assertEqual(len(controls(-1)[0]), 502)
        rows = {p: board(p, 0, backend="python") for p in EAST}
        for p, row in rows.items():
            expected = LABELS[0][int(p[::-1], 2)]
            self.assertEqual(landed(-1, int(packet(p)[::-1], 2), 7), expected)
            for q, other in rows.items():
                diff = {i for i, (a, b) in enumerate(zip(row.data, other.data), row.start) if a != b}
                self.assertEqual(diff, {j for j, a, b in zip((162, 158), p, q) if a != b})

    def test_landings_and_head(self):
        for k, labels in enumerate(LABELS):
            self.assertEqual(len(controls(k)[0]), 369)
            outcomes = [(landed(k, m, 38)+SPINS[k]) % 16 for m in MESSAGES]
            self.assertEqual(len(dictionary(k)), len(set(labels)))
            for i, bits in zip(labels, WORDS):
                for t in range(k):
                    bits = tick(bits, t)
                self.assertEqual((MESSAGES[i] >> 2) & 1, int((bits or "0")[0]))
                new = outcomes[i]
                byte = f"{MESSAGES[new] & 255:08b}"[::-1]
                self.assertEqual(dictionary((k+1) % 5)[byte], tick(bits, k))
        self.assertEqual((landed(2, MESSAGES[1] ^ 4, 38)+SPINS[2]) % 16, LABELS[3][0])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_eastern_generation(self):
        for pair in EAST:
            steps = 5 if pair == "11" else 0
            r = replay(pair, steps, generated=True)
            self.assertEqual(r.queues[0], "0"+pair+"00")
            if steps:
                self.assertEqual(r.queues[2:4], ("100"+Y, "00"+Y+X))
                self.assertEqual(r.queues[5], Y+X)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_generated_high(self):
        y = replay("10", 10, future="010110")
        z = replay("10", 10, clear=True, future="010110")
        self.assertEqual(z.intervention, (140358, 174))
        self.assertEqual(y.queues[:8], z.queues[:8])
        self.assertEqual(y.queues[5], Y)
        self.assertEqual(y.heads, "0100000100")
        self.assertEqual((y.queues[8], z.queues[8]), ("00"+X, "00"))
        self.assertEqual((y.queues[10], z.queues[10]), (X, ""))


if __name__ == "__main__":
    unittest.main()
