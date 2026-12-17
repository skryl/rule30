import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import EXE, sample
from research.tag_relay_apex.busy.tag_relay_apex_busy import (
    INITIAL, PERIOD, RETRY, board, controls, diagnostic, observe, read, replay,
)
from research.tag_relay_apex.overview.tag_relay_apex_message import MESSAGES


class Busy(unittest.TestCase):
    def test_register(self):
        self.assertEqual(PERIOD, 17294)
        self.assertEqual(RETRY, (68804, 163))
        self.assertEqual(len(controls()[0]), 369)
        for i in [11, 1, 7, 9, 5, 2, 8, 15, 3]:
            msg = word(MESSAGES[i], 38)
            head, emitted, queued = read(msg)
            self.assertEqual(head == "0110", i in {9, 5})
            self.assertEqual(queued, i == 7)
            self.assertEqual(emitted == "01100110", msg[5] == msg[16] == "1")
            self.assertEqual(emitted == "10000000", i in {11, 2})
            self.assertEqual(emitted == "0110", i == 1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_first_missed(self):
        _, trace, last = replay("1", 6, left="1010", right="10011")
        self.assertEqual([r.phase for r in trace], [11, 1, 7, 9, 5, 5])
        self.assertEqual([r.wire for r in trace], ["0000"]*3+["0110"]*3)
        self.assertEqual([r.gate for r in trace], list("111100"))
        self.assertEqual([r.forwarded for r in trace], ["0000"]*4+["0110"]*2)
        self.assertEqual([r.high for r in trace], list("000011"))
        self.assertEqual(last, "0110"*4)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_controls(self):
        west = {board(i, 4).data[:-WIDTHS[i]] for i in INITIAL.values()}
        self.assertEqual(len(west), 1)
        for w in ("10", "0", ""):
            _, trace, _ = replay(w, 4)
            self.assertEqual([r.high for r in trace], list("0000"))
            self.assertEqual([r.wire for r in trace], ["1000" if w == "10" else "0000", "0000"]*2)
            self.assertEqual(observe(INITIAL[w], 4), ())

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_conditional_open(self):
        for allow in (False, True):
            for erase in (False, True):
                self.assertEqual(diagnostic(allow, erase),
                                 ("0110", "1") if allow and not erase else ("0000", "0"))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_unclocked_and_retry_interruption(self):
        self.assertEqual(observe(11, 6), (71285, 88579))
        self.assertEqual(observe(11, 6, flips=[RETRY]), ())
        _, data = sample(board(11, 6), [(t, 0, max(WIDTHS)) for t in (69176, 86470, 103764)],
                         flips=[RETRY])
        for x, label in zip(data, (2, 8, 2), strict=True):
            self.assertTrue(x.startswith(word(PHASES[label], WIDTHS[label])))


if __name__ == "__main__":
    unittest.main()
