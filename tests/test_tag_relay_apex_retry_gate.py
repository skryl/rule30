import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import WIDTHS
from research.tag_relay_apex.overview.tag_relay_apex_message import MESSAGES
from research.tag_relay_apex.retry_gate.tag_relay_apex_retry_gate import RECLOSE, RETRY, decode, replay


class RetryGate(unittest.TestCase):
    def test_message_taps(self):
        self.assertEqual((RETRY.visit, RETRY.message), (17208, (16852, 151)))
        self.assertEqual((RECLOSE.visit, RECLOSE.message), (17036, (16712, 137)))
        for r in (RETRY, RECLOSE):
            self.assertEqual(len(r.controls()[0]), 369)
            for i in (9, 5, 6):
                head, write, waiting, erased = decode(r, word(MESSAGES[i], 38))
                self.assertEqual((head, write, waiting), ("0110", "01100110", False))
                self.assertEqual(erased, i == 6)
        with self.assertRaises(ValueError):
            replay(nick=[4], blank=[4])

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_same_material(self):
        for r in (RETRY, RECLOSE):
            west = {r.board(s, 3).data[:-WIDTHS[r.phase(s)]] for s in ("1", "10", "0", "")}
            self.assertEqual(len(west), 1)

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_complete_losses(self):
        run = replay(steps=8, blank=[3, 4, 5], nick=[6], right="10111")
        self.assertEqual([v.wire for v in run.visits[3:]], ["0110"]*5)
        self.assertEqual([v.arriving for v in run.visits[3:]], [9, 6, 6, 5, 5])
        self.assertEqual([v.received for v in run.visits[3:]],
                         ["0000", "0000", "0000", "0010", "0110"])
        self.assertEqual(run.hits, (6*RETRY.visit+2104, 7*RETRY.visit+2104))
        self.assertEqual(run.remaining, "0110"*6)

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_feedback(self):
        run = replay(steps=9, receiver=RECLOSE, blank=[4, 6])
        self.assertEqual([v.phase for v in run.visits[3:]], [9, 5, 9, 5, 9, 5])
        self.assertEqual([v.arriving for v in run.visits[3:]], [9, 6, 9, 6, 9, 5])
        self.assertEqual([v.wire for v in run.visits[3:]], ["0110"]*6)
        self.assertEqual([v.sent for v in run.visits[3:]], ["0000", "0110"]*3)
        self.assertEqual(run.hits, (8*RECLOSE.visit+2104,))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_ordinary_and_draining(self):
        for r in (RETRY, RECLOSE):
            run = replay("10", 4, receiver=r, blank=[0], nick=[3])
            self.assertEqual(run.hits, ())
            self.assertEqual([v.appended for v in run.visits], ["10000000", ""]*2)
            dead = replay("0", 2, receiver=r, blank=[1])
            self.assertEqual((dead.remaining, dead.hits), ("", ()))


if __name__ == "__main__":
    unittest.main()
