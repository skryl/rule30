"""Cross-check the inverse diagonal update against independent bit steps."""

import random
import subprocess
import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN


def reference(ticks, clock, mode, target):
    if not mode:
        target = "01111111"
    elif mode == "--difference":
        target = "10000010"
    # Nearest site first, matching the order of the inverse sweep.
    phase = (1 - len(target) % 2) if mode == "--load" else int(bool(mode))
    v = list(map(int, target[::-1]))
    for u in range(ticks):
        n = len(v)
        v.extend(int((i + u) % 2 == phase) for i in range(n, n+3))
        pair = int(clock[(ticks-1-u) % len(clock)])
        for j, value in enumerate(v):
            v[j] = value ^ int(pair != 0)
            pair = ((pair << 1) | v[j]) & 3
    return "".join(map(str, v[::-1]))


@unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin")
class DiagonalPin(unittest.TestCase):
    def test_backends(self):
        backends = ["scalar", "auto"]
        for backend in ("avx2", "avx512"):
            probe = subprocess.run([PIN, "--backend", backend], input="1 " + "0"*17,
                                   text=True, capture_output=True)
            if probe.returncode:
                self.assertIn("unsupported backend", probe.stderr)
            else:
                backends.append(backend)
        rng = random.Random(5321)
        for t in (0, 1, 2, 17, 31, 32, 33, 63, 64, 65, 96, 127, 128, 129, 206):
            for mode in ("", "--difference", "--load"):
                target = "".join(rng.choices("01", k=1 + t % 43))
                period = 2 if mode == "--load" and t % 2 else 17
                if mode == "--load" and t > 2 and t % 3 == 0:
                    period = t  # full, non-repeating Reed history in a Birch install
                clock = "".join(rng.choices("0123", k=period))
                args = [PIN, mode] if mode else [PIN]
                text = f"{t} {clock}" + (f" {target}" if mode == "--load" else "")
                expected = reference(t, clock, mode, target)
                for backend in backends:
                    out = subprocess.check_output([*args, "--backend", backend],
                                                  input=text, text=True)
                    self.assertEqual(out.strip(), expected, (backend, mode, t))

    def test_rejects_bad_arguments(self):
        for flags, data in ((["--load"], "1 01 2"), ([], "1 01"),
                            (["--backend", "unknown"], "12 " + "2"*17),
                            (["--bad"], "1 " + "0"*17)):
            result = subprocess.run([PIN, *flags], text=True, input=data, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
