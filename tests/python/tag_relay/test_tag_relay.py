"""Generated-borrow handoff to a stationary cyclic-tag queue."""

from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_home.hidden_tile_holly_home import word
from research.general.orbits.orbits import EXE, sample
from research.general.packets.relay import evolve, packed
from research.tag_relay.overview.tag_relay import DELAY, PINS, WRITE, board, pins, replay


class Local(unittest.TestCase):
    def test_borrow_cone(self):
        for a, b in product(range(2), repeat=2):
            data = packed(word(219, 8)+pins(a, b))
            q = (1-a) & b
            self.assertEqual((evolve(data, 2) >> 15) & 1, 1-q)
            self.assertEqual((evolve(data, 3) >> 13) & 3, 3-q)
            self.assertEqual(evolve(data, 4) & 8191, 5016+2048*q)

    def test_invalid(self):
        for a, b in ((-1, 0), (1, 2)):
            with self.assertRaises(ValueError):
                pins(a, b)
        with self.assertRaises(ValueError):
            board(0, 1, 0)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_program_independent(self):
        base = board(0, 0, 4)
        for a, b in product(range(2), repeat=2):
            x = board(a, b, 4, right="11100")
            delta = [i+x.start for i, pair in enumerate(zip(x.data, base.data)) if pair[0] != pair[1]]
            self.assertEqual(delta, [j for j, bit in zip(PINS, (a, b)) if bit])
            for edit in (False, True):
                _, (sign, packet) = sample(x, [(4, 53, 2), (DELAY, 4, 4)],
                                           flip=WRITE if edit else None)
                q = (1-a) & b
                self.assertEqual(sign, f"{q}1")
                self.assertEqual(packet[0]+packet[2:], f"0{1-(q ^ edit)}1")

    def test_clock(self):
        live = replay(1, 1, right="11001")
        halt = replay(1, 1, edit=True, right="11001")
        natural = replay(0, 1)
        self.assertEqual(live.tapes, ("111", "11", "101", "01", "1"))
        self.assertEqual(halt.tapes, ("101", "01", "1", "", ""))
        self.assertEqual(live.alarms, ())
        self.assertEqual(halt.alarms, (209671,))
        self.assertEqual((natural.tapes, natural.sensor), (halt.tapes, halt.sensor))
        self.assertEqual([t for t, (a, b) in enumerate(zip(live.sensor, halt.sensor)) if a != b],
                         [209997])


if __name__ == "__main__":
    unittest.main()
