import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.post_tocsin.double_relay_bobbin_track_post_tocsin import Order, Reading, board, pulses, read, replay
from research.general.orbits.orbits import EXE


class TocsinTests(unittest.TestCase):
    def test_wait(self):
        # Input-independent decoding of a partial column with forty holds.
        c = 128720
        z = list("0"*(c+55053+40*17982+1340))
        z[c] = z[-1340] = z[-1] = "1"
        s = "".join(z)
        self.assertEqual(tuple(read(s)), (Reading(c, c+22148, 0, len(s)-1340,
                                                   len(s)-1340+52554),))
        self.assertEqual(tuple(pulses(s)), (len(s)-1,))
        self.assertEqual(tuple(pulses(s[:-1])), ())
        z[c+22148] = "1"
        self.assertEqual(tuple(pulses("".join(z[:c+22149]))), (c+22148,))
        with self.assertRaises(ValueError):
            tuple(read("".join(z)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Order(-1, False)
        with self.assertRaises(ValueError):
            replay((), 1)
        with self.assertRaises(ValueError):
            replay((Order(0, True),), 0, armed=14522)
        with self.assertRaises(ValueError):
            replay((Order(0, True),), 0, edit=1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_recurrent(self):
        p = (Order(0, True), Order(2, False))
        cold = replay(p, 0, armed=14521)
        self.assertEqual(cold, (Reading(143241, 165389, 0, 198294, 250848),
                                Reading(394089, 416237, 1, 485106, 537660)))
        self.assertEqual(tuple(r.pulse for r in cold), (199633, 416237))
        self.assertEqual(board(p, 0).data[:-1], board(p, 1).data[:-1])
        early = replay(p, 0, edit=0)
        self.assertEqual(tuple(r.pulse for r in early), (165389, 486445))
        self.assertEqual(cold[1].pulse-cold[0].pulse, 216604)
        self.assertEqual(early[1].pulse-early[0].pulse, 285092+2*17982)
        changed = replay(p, 0, edit=1)
        self.assertEqual(changed[0], cold[0])
        self.assertEqual(changed[1].pulse, 486445)
        self.assertEqual(changed[1].next, cold[1].next)
        self.assertEqual(changed[1].pulse-cold[1].pulse, 34244+2*17982)


if __name__ == "__main__":
    unittest.main()
