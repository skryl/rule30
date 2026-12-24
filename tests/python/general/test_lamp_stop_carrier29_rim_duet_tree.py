from itertools import product
from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_duet_tree as tree
from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import EXE


class ChoiceTree(TestCase):
    def test_panels(self):
        for a, b in product(range(2), repeat=2):
            self.assertEqual(tree.panel(150, a, b), route.selector(a, b))
        for d in range(12):
            c = tree.span(d)
            r = c.units
            v = tree.size(r)
            u = tree.size(tree.trim(r))
            self.assertEqual((3*v.drift+u.drift) % 29, 0)
            self.assertEqual(v.ticks % 29, 0)
            self.assertEqual(tree.span(d+1).units, (3*v.drift+u.drift)//29+r)
            q, shift = tree.align(d)
            self.assertEqual(shift % 35, 0)
            w = tree.size(q).width+c.width+tree.size(tree.wall(d)).width
            self.assertEqual((w-shift) % tree.fan.WIDTH, 0)
            self.assertLessEqual(q, 53)
            dates = tree.detections(d)
            self.assertEqual(len(dates), 1 << d)
            self.assertEqual(dates, sorted(set(dates)))

    def test_cost_balance(self):
        for a, b in product(range(2), repeat=2):
            charges = [(1-p) & q for p, q in [(a, b), (a, 1-b), (1-a, 1)]]
            self.assertEqual(sum(charges), 1)
        self.assertEqual(tree.span(1), (153758, 111737))
        self.assertEqual(tree.span(2), (2427068, 1781035))
        self.assertEqual(tree.detections(2), [553736, 561218, 707494, 714976])

    def test_truth_table(self):
        pairs = ("00", "01", "10", "11")
        for a, b, c in product(pairs, repeat=3):
            cmds = (a, b, c)
            x = int(a == "01")
            y = int((c if x else b) == "01")
            expect = 2*x+y
            self.assertEqual(tree.logical(cmds, "0011"), expect)
            flips, sites, flags, leaf = tree.inspect(cmds, "1100")
            self.assertEqual(leaf, expect)
            self.assertEqual(flags, [x, y])
            self.assertEqual(flips, [])
            self.assertEqual([p[1] for p in sites], [211620, 211293, 11797, 11470])
            self.assertEqual(sites[2][0], 523315+153758*x)

    def test_literals(self):
        a, b, c, d = [tree.board((s,), "01") for s in ("00", "01", "10", "11")]
        self.assertEqual(len(set((row.start, len(row.data), row.left, row.right)
                                 for row in (a, b, c, d))), 1)
        # Every physical bit is constant or depends on only one input.
        for bits in zip(a.data, b.data, c.data, d.data):
            self.assertIn("".join(bits), ("0000", "1111", "0011", "1100", "0101", "1010"))
        z = tree.board((), "0")
        self.assertEqual(a.left, z.left)
        start = min(a.start, z.start)
        for i in range(start-3741, start):
            self.assertEqual(a[i], z[i])
        idle = tree.board(("00",), "01", fire=False)
        self.assertEqual([a.start+i for i, (x, y) in enumerate(zip(a.data, idle.data)) if x != y],
                         [tree.align(1)[1]+8])
        self.assertEqual([a[i] for i in range(20000, 20105)], [z[i] for i in range(20000, 20105)])

    def test_validation(self):
        for cmds, leaves in [((), ""), ((), "01"), (("0",), "10"), (("11",), "110"),
                             (("12",), "10"), ((), "X")]:
            with self.assertRaises(ValueError):
                tree.board(cmds, leaves)
        with self.assertRaises(ValueError):
            tree.observe(["01"], "00", edits=(0,), fire=False)
        for edits in [(-1,), (1,), (0, 0)]:
            with self.assertRaises(ValueError):
                tree.inspect(["01"], "00", edits)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_one_choice(self):
        self.assertEqual(tree.observe(["01"], "10", fire=False)[1:], (None, None, None))
        for cmd in ("00", "01", "10", "11"):
            i = int(cmd == "01")
            self.assertEqual(tree.observe([cmd], "10")[1:], (42611+7482*i, 1-i, i))

    @skipUnless(EXE.is_file() and environ.get("RULE30_TREE_WIDE") == "1",
                "set RULE30_TREE_WIDE=1 after building orbit_fast")
    def test_two_choices(self):
        # Distinct outcomes on ordinary orbits. No interventions here.
        for cmd, i in [(("00", "00", "01"), 0), (("00", "01", "01"), 1),
                       (("01", "01", "00"), 2), (("01", "01", "01"), 3)]:
            self.assertEqual(tree.observe(cmd, "0110")[1:],
                             (tree.detections(2)[i], int("0110"[i]), i))

    @skipUnless(EXE.is_file() and environ.get("RULE30_TREE_WIDE") == "1",
                "set RULE30_TREE_WIDE=1 after building orbit_fast")
    def test_interventions(self):
        # A separate causal comparison from the identical loaded board.
        for edits, i in [((0,), 1), ((1,), 2), ((0, 1), 0)]:
            self.assertEqual(tree.observe(["01"]*3, "0110", edits=edits)[1:],
                             (tree.detections(2)[i], int("0110"[i]), i))


if __name__ == "__main__":
    main()
