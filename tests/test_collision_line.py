import itertools
import os
import unittest

from research.collision.line.collision_line import ENTRY, EXAMPLE, UNIVERSAL, board, commands, halted, layout, parse, replay
from research.general.weighted.weighted import reference


class LineTest(unittest.TestCase):
    def test_all_tables(self):
        ops = [("halt",)]
        for name in ("x", "y"):
            ops.extend(("i"+name, i) for i in range(2))
            ops.extend(("d"+name, a, b) for a, b in itertools.product(range(2), repeat=2))
        for table in itertools.product(ops, repeat=2):
            for k in range(5):
                entries = layout(table, k, 0)
                for n in range(k+2):
                    a, b = commands(entries, n), commands(entries, n+1)
                    self.assertEqual(len(a), 2*len(entries)+3)
                    self.assertEqual(reference(a, 0), (int(halted(table, k, 0, n, 0)), 0))
                    changes = [(x, y) for x, y in zip(a, b, strict=True) if x != y]
                    self.assertEqual(changes, [("B", "M")] if n < len(entries)-1 else [])

    def test_interpreter(self):
        self.assertEqual((len(UNIVERSAL), ENTRY), (719, 3))
        entries = layout(UNIVERSAL, 8, ENTRY)
        self.assertEqual(commands(entries, 7), commands(entries, 10**300))
        for n in range(14):
            self.assertEqual(reference(commands(entries, n), 0)[0], halted(UNIVERSAL, 8, ENTRY, n, 0))

    @unittest.skipUnless(os.getenv("COLLISION_LINE_FULL"), "native raw trajectories")
    def test_boards(self):
        p = parse(EXAMPLE)
        reports = [replay(p, 2, 0, x, full=True) for x in range(4)]
        self.assertEqual(reports[1].hits, (1965, 1982, 1999, 2016, 2033, 2050))
        for x in (0, 2, 3):
            self.assertEqual(reports[x].hits, ())
        entries = layout(p, 2, 0)
        rows = [board(commands(entries, n)) for n in range(4)]
        for i, (a, b) in enumerate(zip(rows, rows[1:])):
            self.assertEqual((a.start, a.left, a.right), (b.start, b.left, b.right))
            self.assertEqual(sum(x != y for x, y in zip(a.data, b.data, strict=True)),
                             36 if i < 2 else 0)
        self.assertEqual(replay(UNIVERSAL, 8, ENTRY, 7, full=True).packets, 19)


if __name__ == "__main__":
    unittest.main()
