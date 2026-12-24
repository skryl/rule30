"""Both forced local branches and a real four-input comparison."""

from collections import Counter
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix as mix


class MixTests(unittest.TestCase):
    def test_forced(self):
        outcomes = Counter(mix.synthetic(word, 8) for word in range(256))
        self.assertEqual(outcomes, {3: 208, 7: 32, 12: 16})

    def test_invalid(self):
        for word, p in ((0, 4), (-1, 8), (256, 8), (1, 12)):
            with self.assertRaises(ValueError):
                mix.synthetic(word, p)

    @unittest.skipUnless((mix.port.wave.REPO_ROOT / "preload_fast").is_file(), "make preload_fast")
    def test_physical(self):
        result = mix.verify()
        self.assertEqual(result.taps, (30, 118))
        self.assertEqual(result.words, (0, 1))
        self.assertIn(result.offset, (3, 7, 12))
        self.assertEqual(result.stride, 16384)
        self.assertIn(result.truth.count("1"), (1, 3))


if __name__ == "__main__":
    unittest.main()
