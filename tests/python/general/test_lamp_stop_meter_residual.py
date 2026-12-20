from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import meter_residual as m
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Residual(TestCase):
    def test_pending(self):
        for count, digit, edit in product((0, 1, 2, 4), range(3), (False, True)):
            with self.subTest(count=count, digit=digit, edit=edit):
                r = m.replay(count, digit, edit=edit)
                self.assertEqual((r.contact, r.control), (int(count == 0),)*2)
                self.assertEqual(r.residual, count-1 if count else None)
                self.assertEqual(r.hits, (3793,) if (count == 0) ^ edit else ())

    def test_one_bit(self):
        r = m.replay(3, 0, width=1, value=1, edit=True)
        self.assertEqual(r[1:], (0, 0, (1489,), 2))


if __name__ == "__main__":
    main()
