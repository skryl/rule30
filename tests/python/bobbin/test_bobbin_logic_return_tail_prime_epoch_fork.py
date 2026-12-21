from itertools import product
from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_fork as fork


class AddressFork(TestCase):
    def test_literals(self):
        ref = fork.literal(0, 0, 0)
        for c, a, b in product(range(2), repeat=3):
            x = fork.literal(c, a, b)
            self.assertEqual((x.start, x.left, x.right), (0, ref.left, "0"))
            self.assertEqual((x[65], x[77], x[70]), (c, a, b))
            self.assertTrue(all(x[j] == ref[j] for j in range(122) if j not in (65, 77, 70)))
            self.assertFalse(any(map(int, x.data[78:])))

    def test_phases(self):
        for a, b in product(range(2), repeat=2):
            low = fork.program(a, b, 0)
            high = fork.program(a, b, 1)
            self.assertEqual(low.data[:-1], high.data[:-1])
            self.assertEqual((low[65], high[65]), (0, 1))
            self.assertEqual((low.start, len(low.data)), (-180, 246))

    @skipUnless(fork.EXE.is_file(), "build orbit_fast")
    def test_registers(self):
        self.assertIn(fork.verify(), ("scalar", "avx2", "avx512"))

    @skipUnless(fork.EXE.is_file() and fork.west.PRELOAD.is_file(), "build orbit_fast and preload_fast")
    def test_generated(self):
        for a, c in product(range(2), repeat=2):
            _, _, bit, d, slots = fork.gate("x", {"x": c}, a, 7)
            self.assertEqual((bit, d, slots), (c, 1-a*c, fork.SLOTS[c]))

    @skipUnless(fork.EXE.is_file() and fork.west.PRELOAD.is_file() and getenv("RULE30_PRIME_FORK") == "1",
                "set RULE30_PRIME_FORK=1 for a full program")
    def test_full(self):
        _, _, bit, d, slots = fork.gate("x", {"x": 1}, 1, 7, full=True)
        self.assertEqual((bit, d, slots), (1, 0, (9, 115, 6185)))
