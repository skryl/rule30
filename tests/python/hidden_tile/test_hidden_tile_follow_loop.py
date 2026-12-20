"""The activated relay hands each output directly to the next opcode."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.follow.hidden_tile_follow_loop import DECODE, OPS, packed, trace
from research.hidden_tile.relay.hidden_tile_relay import install


class FixedLoop(unittest.TestCase):
    def test_table(self):
        self.assertIn(packed(), (REPO_ROOT / "Rule30/HiddenFollowLoopTag.lean").read_text())
        self.assertEqual(len(DECODE), 71)
        self.assertTrue(all(max(u, v) < m+4 for d, m, u, v, _, _ in OPS))

    def test_idle_and_active(self):
        for b, c in product("01", repeat=2):
            word = b+c
            _, seq = trace(word, 3, "python")
            self.assertEqual(seq, trace(word, 3)[1])
            self.assertEqual([e.opcode for e in seq], list(range(11))*3)
            self.assertEqual([e.address for e in seq[:11]],
                             [1, 1-int(b), int(b), 1, 1, 1, 0, 1, int(c), 1-int(c), 1])
            probes = [(e.time, e.site+4, 15) for e in seq]
            _, quiet = sample(install(word, False), probes)
            self.assertTrue(all(int(w[::-1], 2) not in DECODE for w in quiet))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_many_cycles(self):
        word = "001101011101010001"*8
        _, seq = trace(word, 256)
        self.assertEqual(len(seq), 2816)
        self.assertEqual("".join(str(e.address) for e in seq[2::11]), word.ljust(256, "0"))
        for x, y in zip(seq, seq[1:]):
            d, m, *_ = OPS[x.opcode]
            self.assertEqual((y.time, y.site, y.address), (x.time+d, x.site+d-m, x.new))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_interventions(self):
        row = install("01")
        _, seq = trace("01", 2)
        for event in seq:
            d, m, u, v, *_ = OPS[event.opcode]
            t, p = event.time, event.site
            for r in (0, m, u, v):
                _, (result,) = sample(row, [(t+d, p+d-m, 1)], flip=(t, p-m+r))
                self.assertEqual(int(result) != event.new, r in (0, m, (u, v)[event.address]))


if __name__ == "__main__":
    unittest.main()
