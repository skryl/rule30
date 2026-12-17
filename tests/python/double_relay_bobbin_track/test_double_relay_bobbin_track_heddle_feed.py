"""Logic, the literal Penta read and a persistent post-entry alarm."""
import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install, replay as local
from research.double_relay_bobbin_track.heddle_feed.double_relay_bobbin_track_heddle_feed import (
    LEFT_EDGE, MEMORY, OPS, board, contact, logic, replay,
)
from research.hidden_tile.holly.hidden_tile_holly import word
from research.general.orbits.orbits import sample
from research.penta.bridge.penta_bridge import TICK


class Feed(unittest.TestCase):
    def test_gates(self):
        for op, a, b, z in product(OPS, range(2), range(2), range(16)):
            x = install(logic(op, a) + str(b) + word(z, 4), "01011")
            self.assertEqual(local(x, 11).decoded,
                             ((11, (OPS[op][1] >> (a+2*b)) & 1),))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            logic("xor", 2)
        with self.assertRaises(ValueError):
            board("11")
        with self.assertRaises(ValueError):
            replay("10", rounds=0)
        with self.assertRaises(ValueError):
            board("10", "0?")

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast for full inverse")
    def test_shared(self):
        for field in ("", logic("nor", 0), MEMORY):
            x, y = [board(w, field) for w in ("10", "01")]
            self.assertEqual(x.start, LEFT_EDGE)
            self.assertEqual(len(x.left), 143)
            self.assertEqual(x.left, y.left)
            self.assertEqual(x.right, "0")
            self.assertEqual(x.data[:-29], y.data[:-29])
            self.assertNotEqual(x.data[-29:], y.data[-29:])
            self.assertEqual(x.start+len(x.data), 1642+len(field))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast for full inverse")
    def test_source(self):
        for raw, flip in product(("10", "01"), (False, True)):
            b = int(raw[1])
            z = replay(raw, flip=flip)
            self.assertEqual(z.port, b ^ flip)
            self.assertEqual(int(z.column[2]), b ^ flip)
            self.assertEqual(int(z.column[11]), b | flip)
            cap = ((0x5B548DD25A72D2, 0xEE1A16238070F7),
                   (0x18709C46FF7817, 0x736CCBCC35C6F2))
            self.assertEqual(z.window, cap[b][flip])
            y = replay(raw, MEMORY, 128, flip=flip)
            self.assertEqual(y.window, z.window)
            self.assertEqual(y.register[6:], str(b ^ flip) * 123)
            self.assertEqual(y.column.find("01011"), 65 if b ^ flip else -1)

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast for full inverse")
    def test_interventions(self):
        for op, a, raw, flip in product(OPS, range(2), ("10", "01"), (False, True)):
            field = logic(op, a)
            self.assertEqual(contact(field), (2776, 4396))
            x = replay(raw, field, flip=flip)
            b = int(raw[1]) ^ flip
            self.assertEqual(x.port, b)
            self.assertEqual(x.register[:2], str(a) + str((OPS[op][1] >> (a+2*b)) & 1))
            if not flip:
                row = board(raw, field)
                for j, idx in ((2, (1-a)+2*b), (9, a+2*(1-b))):
                    _, out = sample(row, [(TICK+11, 2, 1)], flip=(TICK, j))
                    self.assertEqual(int(out[0]), OPS[op][1] >> idx & 1)
