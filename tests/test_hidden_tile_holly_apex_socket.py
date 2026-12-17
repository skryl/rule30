import os
from pathlib import Path
import unittest

from research.hidden_tile.holly_apex_socket.hidden_tile_holly_apex_socket import PINS, board, certificates, replay, stamp


class SocketTests(unittest.TestCase):
    def test_lean_paths(self):
        lean = (Path(__file__).resolve().parents[1] / "Rule30" /
                "HiddenTileHollyApexSocketCode.lean").read_text()
        patch, edges, paths = certificates()
        self.assertIn(f"def patch : Nat := {hex(patch)}\n", lean)
        self.assertIn(f"def edges : Nat := {hex(edges)}\n", lean)
        for i, path in enumerate(paths):
            self.assertIn(f"private def path{i} : Nat := {hex(path)}\n", lean)

    def test_input_wires(self):
        for v in range(16):
            for w in range(16):
                diff = stamp(v) ^ stamp(w)
                self.assertEqual([i+1954 for i in range(26) if diff >> i & 1],
                                 [x for j, x in enumerate(PINS) if (v ^ w) >> j & 1])

    @unittest.skipUnless(os.getenv("APEX_SOCKET_FULL"), "long exact light cones")
    def test_single_site_differences(self):
        for op in ("shift", "gate"):
            baseline = board(0, op)
            for v in range(16):
                x = board(v, op)
                self.assertEqual((x.left, x.start, x.right, len(x.data)),
                                 (baseline.left, baseline.start, baseline.right, len(baseline.data)))
                self.assertEqual([i+x.start for i, bits in enumerate(zip(x.data, baseline.data))
                                  if bits[0] != bits[1]], [p for j, p in enumerate(PINS) if v >> j & 1])

    @unittest.skipUnless(os.getenv("APEX_SOCKET_FULL"), "long exact light cones")
    def test_thirty_two_runs(self):
        for op in ("shift", "gate"):
            for v in range(16):
                _, path = replay(v, op)
                self.assertEqual(path[0], v)
                if op == "shift":
                    self.assertEqual(path[4], v ^ 15)
                elif v % 4 == 0:
                    p, q = v >> 2 & 1, v >> 3
                    r = 1-(p & q)
                    self.assertEqual(path[1] >> 3, r)
                    self.assertEqual(path[2], p+2*q+4*r+8*(1-(q & r)))


if __name__ == "__main__":
    unittest.main()
