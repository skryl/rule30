from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.moving_reel.station.moving_reel_station import WORDS, literal
from research.moving_reel.yard.moving_reel_yard import DEFECT, contact, duration, replay, stream, transfer
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve


class MovingReelPort(TestCase):
    def test_four_states(self):
        self.assertEqual(contact(0)[2] ^ contact(1)[2], 1 << 15)
        for b in range(2):
            for bits in WORDS:
                for extra in range(16):
                    raw = int(literal(bits)[::-1], 2)
                    word = contact(b)[2] | raw << 16 | extra << 19
                    self.assertEqual(_evolve(word, 10) & 7,
                                     int(literal(transfer(bits, b))[::-1], 2))

    def test_western_isolation(self):
        for west in range(16):
            nominal = _evolve(west | 32508 << 4, 10) & 15
            for fringe in range(32):
                self.assertEqual(_evolve(west | 32508 << 4 | fringe << 19, 10) & 15, nominal)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("000", "01", flip=(1, 2))
        with self.assertRaises(ValueError):
            replay("111", "01", turns=1)


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build native replay and inverse")
class MovingReelYardNative(TestCase):
    def test_read(self):
        for b in ("000", "001"):
            for p in ("11", "110000", "1101001", "1111001"):
                r = replay(b, p, east="1010", right="110")
                parity = p.count("1") % 2
                self.assertEqual(r.visits[1:], (("110", "001")[parity],)*3)
                self.assertEqual(r.changes, (DEFECT,) if parity != int(b[-1]) else ())

    def test_restore(self):
        p = "11100101100"
        r = replay("010", p, turns=4)
        for k, i in ((0, 2), (1, 7), (2, 10)):
            edited = replay("010", p, turns=4, flip=(k, i))
            diff = tuple(j for j, (a, b) in enumerate(zip(edited.column, r.column)) if a != b)
            self.assertEqual(diff, (duration(p)*(k+1)+DEFECT,))
            visits = tuple(j for j, (a, b) in enumerate(zip(edited.visits, r.visits)) if a != b)
            self.assertEqual(visits, (k+1,))

    def test_infinite_stream(self):
        for p in ("001", "01"*8):
            seen = stream("010", p, 1024, right="10110")
            self.assertEqual(seen[1:], (p.count("1") % 2, 1024, -6138))

    def test_four_state_return(self):
        r = replay("000", "0"*16, mapping="0123", turns=4)
        self.assertEqual(r.visits, ("000", "110", "001", "010", "000"))
