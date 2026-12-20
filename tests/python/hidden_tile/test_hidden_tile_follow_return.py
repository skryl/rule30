"""Raw physical rows of a stationary update and two-phase relay logic."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.follow.hidden_tile_follow_return import lean
from research.hidden_tile.follow.hidden_tile_follow_wave import install, panels, stationary
from research.hidden_tile.relay.hidden_tile_relay import install as pulse


def expected(a, b):
    return "".join(f"{op:04b}"[2*a+b] for op in range(16))


class PhaseReturn(unittest.TestCase):
    def test_certificate(self):
        self.assertEqual(lean(), (REPO_ROOT / "Rule30/HiddenFollowReturnTable.lean").read_text())

    def test_stationary(self):
        for a, c in product((0, 1), repeat=2):
            u = int(a == c)
            self.assertEqual(stationary(a, c, "110", "python")[1], f"{a}{u}{1-u}{1-u}{u}")
            self.assertEqual(stationary(a, c, "0001")[1], f"{a}{u}{1-u}{1-u}{u}")

    def test_all_functions(self):
        word = "00110"
        for a in range(2):
            want = [expected(a, int(b)) for b in word]
            self.assertEqual(panels(a, word, backend="python")[1], want)
            self.assertEqual(panels(a, word)[1], want)
            idle, charged = install(0, 0, word), install(1, 0, word)
            self.assertEqual([idle.start+i for i, (b, c) in enumerate(zip(idle.data, charged.data))
                              if b != c], [13])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_recurrence(self):
        for a in range(2):
            word = "0100001100101101010101001011011"*8
            self.assertEqual(panels(a, word, extra=8)[1],
                             [expected(a, int(b)) for b in word+"0"*8])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_activated_pulse(self):
        word = "0110100001101"
        for n, c in enumerate(map(int, word[1:])):
            t, j = 118+68*n, 53-10*n
            points = [(t+10, j-4, 1), (t+13, j-3, 1), (t+37, j-3, 1), (t+47, j, 1)]
            for a in range(2):
                u = int(a == c)
                _, z = sample(pulse(word), points, flip=None if a else (t, j))
                self.assertEqual("".join(z), f"{u}{1-u}{1-u}{u}")


if __name__ == "__main__":
    unittest.main()
