from itertools import product
import unittest

from research.bobbin.relay.bobbin_relay_rail_profile import (
    HEADER, check_cycle, prefix, replay,
)


class Profile(unittest.TestCase):
    def test_all_unknown_triples(self):
        check_cycle()

    def test_single_initial_difference(self):
        suffix, _ = prefix(1, "0101")
        self.assertEqual((suffix | HEADER[0]) ^ (suffix | HEADER[1]), 2)

    def test_storage_and_release(self):
        for n, word in product((0, 1, 3), ("0110", "100")):
            for y in range(2):
                seen, path, xor = replay(y, n, word)
                self.assertEqual(seen, [3, 1]*(2*n + 2) + [3])
                self.assertEqual(xor, y ^ int(word[0]))
                self.assertEqual(replay(1-y, n, word, replace=y), (seen, path, xor))
                self.assertTrue(all(a != b for a, b in zip(path, replay(1-y, n, word)[1])))
