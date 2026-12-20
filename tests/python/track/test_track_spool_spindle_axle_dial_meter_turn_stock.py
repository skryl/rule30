"""A real source reaches the moving register during a long ordinary run."""

from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_turn_stock as stock


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class TurnStock(TestCase):
    def test_generated_pin(self):
        board = stock.layout(0, 0, "00100", "1", [(12, 0, 1), (0, 0, 0)])
        self.assertEqual((board.mark, board.lead, board.align), ((56, 1355113), 73, 90))
        for flip in (None, "source"):
            result, mark, visits = stock.observe(board, flip=flip)
            self.assertEqual((result.bit, result.reports, mark), (1, (194,), 1))
            cycle = (6, 7, 0, 5, 2, 3, 4, 1)
            self.assertEqual([u.value for u in visits], [cycle[k % 8] for k in range(74)])
            self.assertEqual([u.mode for u in visits], [0]*74)
            self.assertEqual([u.pin for u in visits], [1]*73+[int(flip is None)])
            self.assertEqual(visits[-1].tick, 897181)


if __name__ == "__main__":
    main()
