from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import borrow_bell_eighteen_signed as lib
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Signed(TestCase):
    def test_zero_and_intervention(self):
        boards = [lib.layout(f"00{i}00", "1", [(12, 0, 1)]) for i in (0, 1)]
        a, b = boards
        self.assertEqual((a.time, a.source), (b.time, b.source))
        self.assertEqual((a.row.start, a.row.left), (b.row.start, b.row.left))
        expected = tuple(a.time+21+18*i for i in range(10))
        for i, s in enumerate(boards):
            self.assertEqual(lib.sample(s.row, [(*s.source, 1)])[1], [str(i)])
            self.assertEqual(lib.observe(s, 10)[1], () if i else expected)
            for edit in ("source", "contact"):
                self.assertEqual(lib.observe(s, 10, edit=edit)[1], expected if i else ())

    def test_cancel(self):
        x = lib.layout("00100", "1", [(12, 0, 1), (12, 0, -1)])
        self.assertEqual(lib.observe(x, 6)[1], tuple(x.time+21+18*i for i in range(6)))

    def test_positive_mark(self):
        for i in (0, 1):
            x = lib.layout(f"00{i}00", "1", [(3, 0, 1)])
            expected = tuple(x.time+21+18*j for j in range(6))
            self.assertEqual(lib.observe(x, 6)[1], expected if i else ())


if __name__ == "__main__":
    main()
