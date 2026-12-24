"""Check both physical modes and all short complemented source words."""

import unittest
from itertools import product

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_nor as nor


def forced(source):
    """Synthesize local histories for the conditional theorem only."""
    p = len(source)
    word = (*source, *(1-b for b in source))
    u = [word[0], 1, 1, 0, 1, 0, 1, 0, 1]
    for t in range(12*p+20):
        if t >= 4*p:
            yield "".join(map(str, u))
        u = [word[(t+1) % (2*p)], 1,
             *(u[i-2] ^ (u[i-1] | u[i]) for i in range(2, 9))]


class NorTests(unittest.TestCase):
    def test_all_short_words(self):
        for p in (4, 8):
            offsets = set()
            for word in product(range(2), repeat=p):
                report = nor.audit(list(forced(word)), 0, p)
                offsets.add(report.offset)
                self.assertLess(max(report.visits), 3*p+7)
            self.assertEqual(offsets, {3, 7})

    def test_invalid(self):
        rows = list(forced((0, 0, 0, 0)))
        with self.assertRaises(ValueError):
            nor.audit(rows, 0, 2)
        rows[3] = rows[3][:8]+str(1-int(rows[3][8]))
        with self.assertRaises(AssertionError):
            nor.audit(rows, 0, 4)

    @unittest.skipUnless((nor.wire.write.wake.wave.REPO_ROOT / "preload_fast").is_file(), "make preload_fast")
    def test_physical(self):
        _, _, reports = nor.verify()
        self.assertEqual(tuple((r.address, r.offset, r.feedback_stride) for r in reports),
                         ((30, 7, 2), (118, 3, 1)))


if __name__ == "__main__":
    unittest.main()
