"""Check physical input placement, all truth tables and small direct runs."""
from research import REPO_ROOT
from pathlib import Path
import subprocess
import tempfile
import unittest

from research.general.lookup import lookup


class LookupTest(unittest.TestCase):
    def test_raw(self):
        for u in range(16):
            x = lookup.seed(u)
            self.assertLess(x, 1 << 16)
            for k, j in enumerate(lookup.INPUTS):
                self.assertEqual(x ^ lookup.seed(u ^ (1 << k)), 1 << j)

    def test_every_function(self):
        phases, columns, _ = lookup.catalog()
        for mask in range(65536):
            j, d = lookup.select(mask)
            found = sum(((columns[j] >> ((d + p) % 16)) & 1) << u
                        for u, p in enumerate(phases))
            self.assertEqual(found, mask)

    def test_small_replay(self):
        # This independent evolution stops as soon as the first 401
        # sites have synchronized, then checks two full cycles there.
        phases, cols, _ = lookup.catalog()
        prefix = (1 << lookup.PREFIX) - 1
        for u, phase in enumerate(phases):
            x = lookup.seed(u)
            for t in range(lookup.LOCK + 32):
                if t >= lookup.LOCK:
                    r = (phase + t - lookup.LOCK) % 16
                    expected = sum(((c >> r) & 1) << i
                                   for i, c in enumerate(cols[:lookup.PREFIX]))
                    self.assertEqual(x, expected)
                x = lookup.step(x) & prefix

    def test_parity(self):
        self.assertEqual(lookup.select(0x6996), (4915, 10))
        self.assertEqual(lookup.address(0x6996), (551890, -546975))
        self.assertEqual(lookup.address(0x6996, 1), (551906, -546991))

    def test_generated_certificate(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "LookupData.lean"
            lookup.generate(path)
            self.assertEqual(path.read_bytes(),
                             (REPO_ROOT / "Rule30" / path.name).read_bytes())

    def test_invalid(self):
        for x in (-1, 16):
            with self.assertRaises(ValueError):
                lookup.seed(x)
        with self.assertRaises(ValueError):
            lookup.select(65536)
        with self.assertRaises(ValueError):
            lookup.address(0, -1)

    def test_fast_replay(self):
        exe = REPO_ROOT / "lookup_fast"
        if not exe.is_file():
            self.skipTest("build lookup_fast to replay every tick")
        result = subprocess.check_output([str(exe), "replay"], text=True)
        self.assertIn("tables=65536 period=16 first_tick=551880 width=34861", result)

    def test_fast_search(self):
        exe = REPO_ROOT / "lookup_fast"
        if not exe.is_file():
            self.skipTest("build lookup_fast for SIMD cross-check")
        scalar = subprocess.check_output([str(exe), "search", "scalar"], text=True)
        auto = subprocess.check_output([str(exe), "search"], text=True)
        self.assertEqual(scalar.splitlines()[1:], auto.splitlines()[1:])
        self.assertIn("fixed=44227 sites=3,4,9,14", scalar)


if __name__ == "__main__":
    unittest.main()
