"""Four-state transfer verification and independent physical checks."""

import re
import unittest
from itertools import product

from research import REPO_ROOT
from research.bobbin.relay.bobbin_relay_four import (
    STATES, discover, long_record, lower, record, replay, signature, transfer,
)
from research.general.orbits.orbits import EXE


class Four(unittest.TestCase):
    def test_masks(self):
        for a, b, c in product((0, 1), repeat=3):
            expected = tuple(2*((i >> 1)^a)+(b^(c & (i >> 1))) for i in (0, 1, 2, 3, 0))
            self.assertEqual(transfer(record(a, b, c), 26), expected)
            self.assertEqual(record(a, b, c)^record(1-a, b, c), 1 << 9)

    def test_blank_and_raw(self):
        for i, start in enumerate(STATES):
            seen = [start]
            for _ in range(6):
                seen.append(lower(seen[-1], 0))
            self.assertEqual(seen[-1], start)
            x, y = divmod(i, 2)
            self.assertEqual((seen[3][-1] == 2, start[-1] == 2), (x ^ y, y))

    def test_regenerate(self):
        rows = discover()
        self.assertEqual(len(rows), 64)
        self.assertEqual([i for i, (n, _) in enumerate(rows) if n == 43], [22, 25, 38, 41])
        text = (REPO_ROOT / "Rule30/BobbinRelayBankFourLogic.lean").read_text()
        lean = [int(m, 16) for m in re.findall(r"0x[0-9a-f]{12}", text)]
        self.assertEqual([v for _, v in rows], lean)
        for op, (length, mask) in enumerate(rows):
            self.assertEqual(transfer(mask, length), signature(op))

    def test_compact_switch(self):
        for c, h in product((0, 1), repeat=2):
            direct = replay(c, h)[1]
            edited = replay(c, h, flip=True)[1]
            self.assertEqual(direct[4], c & h)
            self.assertEqual(edited[4], (1-c) & h)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_observed_return(self):
        for a, b, c in product((0, 1), repeat=3):
            self.assertEqual(long_record(a, b, c)[1], f"{a^b}{b}")


if __name__ == "__main__":
    unittest.main()
