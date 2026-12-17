"""Full-cone checks for the two-bit example. No time bound enters the Lean result."""

from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.compass_queue.flare_focus.compass_queue_flare_focus import tap, upper
from research.forward_loom.pocket.forward_loom_pocket import AGE, PROGRAM, SEED, calibrate, install, launches, replay
from research.general.orbits.orbits import EXE


class Pocket(TestCase):
    def test_calibration(self):
        self.assertEqual(calibrate(), AGE)
        self.assertEqual(upper(SEED, 11, AGE), 0xa66a1dfa62)
        self.assertEqual([tap(SEED, i) for i in (2, 5, 8, 11)], [-7, -22, -27, -35])
        for w in ("", "0", "101", "01x"):
            with self.assertRaises(ValueError):
                install(w)

    def test_input(self):
        for word in ("00", "01"):
            board = install(word)
            self.assertEqual(install(word, "python").row, board.row)
            self.assertEqual((board.row.start, len(board.row.left), board.row.right), (9, 143, "0"))
        for word, first in (("01", 1), ("11", 4)):
            visits = list(PROGRAM.states(word, first+18))
            self.assertEqual(visits[first::3], [(1, "1")]*7)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native orbit and inverse")
    def test_ordinary_and_edited(self):
        for a, size, tick, pin, loss in (("0", 1838, 216, 2031, 4274),
                                          ("1", 29153, 3784, 32906, 69592)):
            for b in "01":
                for edited in (False, True):
                    with self.subTest(word=a+b, edited=edited):
                        r = replay(a+b, diagnostic=edited)
                        self.assertEqual((r.width, r.opening, r.pin), (size, tick, pin))
                        high = (b == "0") ^ edited
                        self.assertEqual(r.high, high)
                        self.assertEqual((r.first_triple, r.first_loss, r.first_0011),
                                         (loss-1, loss, loss+1) if high else (None, None, None))
                        self.assertEqual(r.checked_through, loss+22)
                        if b == "0":
                            self.assertEqual((r.visits[-1].tick, r.visits[-1].site), (tick, pin))

    @skipUnless(INVERSE_EXE.is_file(), "needs native inverse")
    def test_generated(self):
        points = list(launches("10", install("10")))
        self.assertEqual([(v.tick, v.site, v.tape, v.empty) for v in points],
                         [(0, 29150, "10", 0), (3080, 32215, "01", 0),
                          (3272, 32402, "1", 0), (3784, 32906, "", 1)])
