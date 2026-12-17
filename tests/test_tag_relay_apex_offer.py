import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.offer.tag_relay_apex_offer import PERIOD, accepts, controls, replay


class Offer(unittest.TestCase):
    def test_each_branch(self):
        face = controls(backend="python")
        self.assertEqual(len(face), 251)
        patch = z = int(face[::-1], 2)
        edges = []
        for _ in range(169):
            edges.append(z & 3)
            z ^= (z >> 1) | (z >> 2)
        for b in (0, 1):
            for i in range(16):
                data = (2+b+4*i) << 251
                out, width, _ = _certificate(patch | data, 257, edges)
                label = 13 if b or accepts(word(i, 5)) else 5
                self.assertGreaterEqual(width, WIDTHS[label])
                self.assertEqual(out % (1 << WIDTHS[label]), PHASES[label])

    def test_dictionary_and_collision(self):
        selected = [i for i in range(16) if accepts("0"+word(i, 4))]
        self.assertEqual(selected, [2, 4, 6, 10, 12, 14])
        self.assertFalse(any(accepts("1"+word(i, 4)) for i in range(16)))
        for tail in ("0110", "1000"):
            s = "1"+tail*32
            t = "".join(str(int(l) ^ (int(m) | int(r))) for l, m, r in zip(s, s[1:], s[2:]))
            if tail == "0110":
                expected = t
            else:
                self.assertEqual(t, expected)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_retry(self):
        _, rows, hits = replay()
        self.assertEqual(rows[0], ("00110", "00110"))
        self.assertEqual(hits, tuple(PERIOD*k for k in range(1, 5)))
        for j in (86, 87):
            self.assertEqual(replay(edits=[(0, j)])[2], hits)
        _, rows, hits = replay(edits=[(0, 86), (0, 87)])
        self.assertEqual(rows[:3], (("00110", "00000"), ("01010", "01010"), ("00110", "00110")))
        self.assertEqual(hits, (35883, 47844))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_controls_and_lock(self):
        for east, data in (("01000111110110010", "01000"), ("00001110001000101", "00000")):
            _, samples, hits = replay(1, east)
            self.assertEqual(samples[0], (data, data))
            self.assertEqual(hits, ())
        self.assertEqual(replay(edits=[(k, j) for k in (1, 2, 3) for j in range(84, 89)])[2],
                         (11961, 23922, 35883, 47844))


if __name__ == "__main__":
    unittest.main()
