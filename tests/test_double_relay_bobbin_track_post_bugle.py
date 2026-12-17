import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.post_bugle.double_relay_bobbin_track_post_bugle import Order, board, replay
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.overview.tag_relay_apex_return import period, turn


def turns(pair, spins):
    labels = [pair]
    for k in spins:
        labels.append(tuple(turn(k, i) for i in labels[-1]))
    return labels, sum(map(period, spins))


class BugleTest(unittest.TestCase):
    def test_labels(self):
        for spins, high in (((5, 1, 0, 4), True), ((5, 0, 4, 1), False)):
            states, elapsed = turns((10, 4), spins)
            self.assertEqual(elapsed, 67628)
            self.assertEqual(states[-1], (14, 15))
            self.assertEqual([i for i, z in enumerate(states) if 5 in z],
                             [3] if high else [])
        for spins, low, invert in (((6, 2, 3, 14), True, True),
                                   ((6, 1, 3, 15), True, False),
                                   ((1, 7, 4, 13), False, True),
                                   ((0, 11, 5, 9), False, False)):
            states, elapsed = turns((14, 15), spins)
            self.assertEqual(elapsed+1600, 70518)
            self.assertEqual(states[-1], (15, 2) if invert else (2, 15))
            self.assertEqual([i for i, z in enumerate(states) if 5 in z],
                             [1] if low else [])

    def test_input(self):
        with self.assertRaises(ValueError):
            Order(-1)
        with self.assertRaises(ValueError):
            replay((), 0)
        with self.assertRaises(ValueError):
            replay((Order(),), 0, edit=2)
        with self.assertRaises(ValueError):
            board((Order(),), 2)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_live_switch(self):
        p = (Order(), Order(1), Order())
        silent = replay(p, 0)
        self.assertEqual(silent.starts, ())
        self.assertGreater(silent.candidates, 0)
        self.assertEqual(silent.times, (0, 138628, 295238, 433866))
        self.assertEqual(board(p, 0).data[:-1], board(p, 1).data[:-1])
        live = replay(p, 0, edit=1)
        self.assertEqual(live.gates, ("01100", "01100", "01101", "01101"))
        self.assertEqual(live.starts, (191811, 348421))
        self.assertEqual(live.times, silent.times)
        self.assertEqual(replay(p, 1, edit=1).starts, (53183,))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_alternating(self):
        p = tuple(Order(k, True, True, True) for k in (0, 2, 0))
        short, long = 104384, 172872+17982*2
        for v, a, b in ((0, short, long), (1, long, short)):
            u, w, z = replay(p, v).starts
            self.assertEqual((w-u, z-w), (a, b))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_suppress(self):
        p = (Order(0, True, False, False), Order(0, False, False, True))
        self.assertEqual(replay(p, 1).starts, (138628+87427,))
        self.assertEqual(replay(p, 0).starts, ())


if __name__ == "__main__":
    unittest.main()
