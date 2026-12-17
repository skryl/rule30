from itertools import product
from unittest import TestCase

from research.compass_bell.overview.compass_bell import Target
from research.compass_bell.duet.compass_bell_duet import EXAMPLE, cadence, extra, scale
from research.compass_bell.heads.compass_bell_heads import Diagram, Panel, Reader, colour, hop, move, replay, scan
from research.general.rule30.rule30 import Program


class TestCompassBellHeads(TestCase):
    def test_one_diagram(self):
        for word, want in (("", [(None, False)]), ("0", [("0", False), (None, False)])):
            _, rows, reads, depth = replay(EXAMPLE, word)
            self.assertEqual([(r.bit, r.gate) for r in rows], want)
            self.assertEqual([r.main for r in rows], [r.auxiliary for r in rows])
            self.assertGreater(reads, depth)
        marked = Target(Program(("",)), 0)
        _, rows, _, _ = replay(marked, "1")
        self.assertEqual([(r.bit, r.gate) for r in rows], [("1", True), (None, False)])
        self.assertEqual(rows[0].tick, 53)

    def test_scan_and_return(self):
        board = Diagram(1, 96)
        heads = [Reader(board) for _ in range(32)]
        for i, pin in enumerate(heads):
            move(pin, 32 * i)
            self.assertEqual(colour(pin), (i + 1) % 13)
        for i, j in product(range(1, 33), repeat=2):
            if i == j:
                continue
            x, y = heads[i - 1], heads[j - 1]
            flag, far = scan(x, y)
            self.assertEqual(flag, (i & -i) >= (j & -j))
            self.assertEqual(flag and not far, (i & -i) > (j & -j))
            for u in (2, 8, 16):
                if u in (i, j):
                    continue
                same, _ = scan(x, y, heads[u - 1])
                self.assertEqual(same, (i - j) % u == 0)
            self.assertEqual((x.site, y.site), (-2, -2))

    def test_chase(self):
        board = Diagram(17, 96)
        a, b = Reader(board), Reader(board)
        s = 17
        for _ in range(7):
            hop(a, b)
            s += s & -s
            self.assertEqual((a.site, b.site), (-2, -2))
            self.assertEqual(a.time, b.time)
            self.assertEqual(a.time, 32 * (s - 17))

    def test_compiled_constants(self):
        for z in (0, 1, 3, 9, 42, 10**36):
            reader = Panel(EXAMPLE.program.rules, EXAMPLE.mark, z)
            self.assertEqual((reader.cap, reader.extra), (scale(z), extra(z)))
            slot = (0, False)
            for i in range(16):
                for fresh, bit in product((True, False), "01"):
                    self.assertEqual(reader.rate(slot, fresh, bit), cadence(EXAMPLE, z, i, fresh, bit))
                slot = reader.advance(slot)

    def test_replay_bounds(self):
        with self.assertRaises(ValueError):
            replay(EXAMPLE, "0", steps=0)
        with self.assertRaises(ValueError):
            replay(EXAMPLE, "0", width=3)
