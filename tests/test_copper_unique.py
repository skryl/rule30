"""Independent finite checks of the intermediate words in CopperUnique."""
from unittest import TestCase

from research.coupler.overview.coupler import PHASE, STOCK, install, stages
from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import COLUMNS


class TestCopperUnique(TestCase):
    def test_phase(self):
        wall = install(0, 0).left
        self.assertEqual(len(wall), 533)
        self.assertEqual(len({wall[i:] + wall[:i] for i in range(533)}), 533)
        self.assertEqual(40 * 40 % 533, 1)

    def test_quiet_transient(self):
        """The first 16 extension cells and first six stock bits suffice."""
        for t, (size, word, _) in enumerate(stages(1)):
            extension = sum((COLUMNS[40-i] >> ((PHASE+t-1) % 13) & 1) << i
                            for i in range(16))
            self.assertNotEqual((extension ^ word) % (1 << min(size, 16)), 0)
            if t:
                self.assertNotEqual((STOCK ^ word) % (1 << min(size, 6)), 0)

    def test_synchronized_relay(self):
        """A transported packet does not contain a fresh sender preamble."""
        for tail in ("0", "1", "1001001101101"):
            k = 5
            queries = [(129*n, 41*(k-n)+1, 8) for n in range(k+1)]
            row = install(k, 0, tail)
            _, cells = sample(row, queries)
            self.assertEqual([int(bits[::-1], 2) for bits in cells],
                             [STOCK % 256] + [0x7b]*k)
