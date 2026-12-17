import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_hub.hidden_tile_holly_hub import OPS, board, replay
from research.general.orbits.orbits import EXE


class HubTests(unittest.TestCase):
    def test_errors(self):
        for bits, program in (("03", [(0, 1)]), ("110", []), ("000", [(1, 2)])):
            with self.assertRaises(ValueError):
                board(bits, program)
        with self.assertRaises(ValueError):
            replay("100", [(1, 0)], flip=1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class HubReplayTests(unittest.TestCase):
    def test_all_inputs_and_admissions(self):
        for op in OPS.values():
            for i in range(8):
                bits = f"{i:03b}"
                expected = op[1] ^ (op[0] and bits == "100")
                for edit in (None, 0):
                    r = replay(bits, [op], flip=edit, right="10011")
                    self.assertEqual(r.pins, (expected,))
                    self.assertEqual(r.packets, (bits, bits[1:]+str(expected ^ (edit == 0))))
                    self.assertIsNone(r.starts)

    @unittest.skipUnless(os.getenv("HUB_FULL") == "1", "set HUB_FULL=1 for longer runs")
    def test_every_triple(self):
        d = "0001011100"
        r = replay("101", [OPS[c] for c in d])
        self.assertEqual(r.packets[3:], tuple(d[k:k+3] for k in range(8)))
        self.assertEqual(set(r.packets[3:]), {f"{i:03b}" for i in range(8)})

    @unittest.skipUnless(os.getenv("HUB_FULL") == "1", "set HUB_FULL=1 for longer runs")
    def test_tag_and_edit(self):
        control = [OPS[c] for c in "c0cc0c"]
        live = replay("100", control, scan=True)
        stopped = replay("010", control, scan=True)
        edited = replay("100", control, flip=3, scan=True)
        self.assertEqual(live.packets, ("100", "001", "010")*2+("100",))
        self.assertEqual(live.pins, (1, 0, 0)*2)
        self.assertEqual(live.starts, ())
        self.assertEqual(stopped.packets, ("010", "100")+("000",)*5)
        self.assertEqual(stopped.starts, (140039, 209576, 279113, 348650))
        self.assertEqual(edited.packets, live.packets[:4]+("000",)*3)
        self.assertEqual(edited.starts, (279113, 348650))


if __name__ == "__main__":
    unittest.main()
