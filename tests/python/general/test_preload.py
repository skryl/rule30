"""Check the inverse compiler by ordinary forward evolution with fixed boundaries."""
import random
from subprocess import run
from unittest import TestCase, skipUnless

from research import REPO_ROOT


EXE = REPO_ROOT / "preload_fast"


@skipUnless(EXE.is_file(), "build preload_fast")
class PreloadTest(TestCase):
    def test_staggered_inversion(self):
        rng = random.Random(30407)
        # Exercise both sides of the SIMD threshold, partial final bytes,
        # whole blocks, multiple blocks, repeated drives and remainders.
        sizes = (1, 249, 1016, 1017, 1024, 1025, 1032, 1279, 2048, 2037,
                 2041, 2042, 2043, 2044, 2045, 2046, 2047, 4172, 18001)
        ticks = (0, 17, 512, 511, 512, 513, 1024, 1537, 2048, 1023,
                 512, 513, 514, 515, 516, 517, 518, 1123, 3422)
        for i, (size, t) in enumerate(zip(sizes, ticks)):
            word = "".join(rng.choices("01", k=size))
            drive = "".join(rng.choices("0123", k=(1, 2, 13, 79, 1231)[i % 5]))
            mask = (1 << size)-1
            for backend in ("scalar", "auto", "avx2", "avx512"):
                result = run([EXE, backend], text=True, capture_output=True,
                             input=f"{t} {drive} {word}\n")
                if result.returncode and backend.startswith("avx") and "unsupported" in result.stderr:
                    continue
                self.assertEqual(result.returncode, 0, result.stderr)
                machine, row = result.stdout.splitlines()
                if backend != "auto":
                    self.assertEqual(machine, backend)
                self.assertEqual(len(row), size)
                x = int(row, 2)
                for j in range(t):
                    # Pair bit 0 is the neighbor and bit 1 the next site.
                    pair = int(drive[j % len(drive)])
                    edge = int(pair != 0) + 2*(pair & 1)
                    x = (x ^ ((x << 1) | (x << 2) | edge)) & mask
                self.assertEqual(x, int(word, 2), (backend, size, t))
