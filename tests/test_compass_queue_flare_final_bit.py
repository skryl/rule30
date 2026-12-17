import unittest

from research.compass_queue.flare_final_bit.compass_queue_flare_final_bit import PROGRAM, install, replay, shape, stamp, tape
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample


class FinalBit(unittest.TestCase):
    def test_emitted_singleton(self):
        for d in range(5):
            g = shape(d)
            n = 6*g.rounds
            for b in (True, False):
                w = tape(d, b)
                states = list(PROGRAM.states(w, n+6))
                self.assertEqual(len(w), 2*g.pairs)
                self.assertLess(len(w), n)
                self.assertEqual({states[t][1][0] for t in range(0, n, 6)}, {"1"})
                self.assertEqual(states[n], (0, str(int(b))))
                if d:
                    self.assertEqual(states[len(w)], (0, tape(d-1, b)))
                self.assertEqual([q for _, q in states[n+1:]],
                                 ["10", "011", "11", "101", "01", "1"] if b else [""])
        self.assertTrue(all(stamp(i) < stamp(i+1) for i in range(2400)))

    def test_common_geometry(self):
        for d in range(3):
            a, b = install(tape(d)), install(tape(d, False))
            self.assertEqual((a.start, len(a.left), a.right, len(a.data)),
                             (9, 143, "0", 1435+3212*(shape(d).rounds-1)))
            self.assertEqual((a.start, a.left, a.right, len(a.data)),
                             (b.start, b.left, b.right, len(b.data)))
            self.assertEqual([j for j, (x, y) in enumerate(zip(a.data, b.data), 9) if x != y],
                             [shape(d).cell])
        self.assertEqual(shape(0).cell, 2024)
        self.assertEqual(install(""), install(tape(0, False)))
        self.assertEqual(install("1"*22), install(tape(0)))

    def test_natural_pair(self):
        for d, t in enumerate((4043, 9763, 26351)):
            a, b = replay(tape(d)), replay(tape(d, False))
            self.assertIsNone(a.lost)
            self.assertIsNone(a.emptied)
            self.assertEqual((b.emptied, b.lost), (6*shape(d).rounds+1, t))
            self.assertEqual(a.column[:t], b.column[:t])
            self.assertEqual((a.column[t], b.column[t]), ("1", "0"))
            self.assertEqual(b.column.find("00"), t-1)
            self.assertEqual([v.observed for v in a.checks[shape(d).rounds:][:7]],
                             ["1", "10", "011", "11", "101", "01", "1"])

    def test_damage_and_recovery(self):
        for d, k in ((0, 7), (0, 29), (1, 17)):
            t = 611+572*k
            stop = replay(tape(d), damage=k)
            save = replay(tape(d), damage=k, rescue=True)
            quiet = replay(tape(d), through=len(save.column)-1)
            self.assertEqual((stop.emptied, stop.lost), (6*k+7, t))
            self.assertEqual(stop.edits, ((t-19, 12),))
            self.assertEqual(save.edits, ((t-19, 12), (t-15, 10)))
            self.assertEqual(stop.column[:t], save.column[:t])
            self.assertEqual(quiet.column, save.column)
            self.assertEqual([(q.tick, q.observed, q.raw) for q in stop.checks[-3:]],
                             [(t-19, "100", "101"), (t-16, "00", "000"), (t-15, "0", "000")])
            self.assertEqual(save.checks[-1].observed, "1")
        self.assertEqual(replay(tape(0, False), rescue=True).column, replay(tape(0)).column)

    def test_cut_controls(self):
        # The pre-singleton edit at 4024 is a physical control only.
        # The live-cycle packet theorem begins one round later, at 4596.
        x = install(tape(0))
        y = replay(tape(0, False), backend="python")
        z = "".join(sample(x, ((t, 2, 1) for t in range(4044)), flips=[(4024, 12)])[1])
        self.assertEqual(z, y.column[:4044])
        self.assertEqual(replay(tape(0), damage=7, backend="python"),
                         replay(tape(0), damage=7))

    def test_receiver_only(self):
        # A site-10 rescue restores the clock, but fails at the next
        # phase-zero queue read. Rescue at 11 instead can delay a loss.
        x = install(tape(0))
        u = stamp(48)
        p = [(stamp(54), 10, 1)]
        self.assertEqual(sample(x, p)[1], ["1"])
        self.assertEqual(sample(x, p, flips=[(u-4, 12), (u, 10)])[1], ["0"])
        z = "".join(sample(x, ((t, 2, 1) for t in range(u+27)),
                           flips=[(u-4, 12), (u-1, 11)])[1])
        self.assertEqual(first_break(z), u+26)

    def test_domain(self):
        for w, opts in (("", {}), ("1"*22, {}), (tape(0), {"rescue": True}),
                        (tape(0), {"damage": 6}), (tape(0, False), {"damage": 7}),
                        (tape(0), {"through": 4042})):
            with self.assertRaises(ValueError):
                replay(w, **opts)
        with self.assertRaises(ValueError):
            tape(-1)


if __name__ == "__main__":
    unittest.main()
