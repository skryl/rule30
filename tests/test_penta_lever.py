from itertools import product
from unittest import TestCase, main, skipUnless

from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, PIN
from research.general.orbits.orbits import EXE
from research.penta.lever.penta_lever import PINS, TABLE, WIDTH, follow, layout, replay
from research.penta.slant.penta_slant import source
from research.general.rule30.rule30 import words


class LeverSource(TestCase):
    def test_every_short_pair(self):
        for u, v in product(words(4), repeat=2):
            x, y = (layout(a, u, v) for a in (0, 1))
            self.assertEqual(x.bits, y.bits)
            self.assertEqual(follow(x.tape)[1], u.count("1") < v.count("1"))
            self.assertFalse(follow(y.tape)[1])
            pulse, quiet = (list(TABLE.states(p.tape, len(p.tape)))[-1] for p in (x, y))
            self.assertEqual((pulse[0], quiet[0]), (0, 0))
            self.assertEqual((pulse[1][:3], quiet[1][:3]), ("100", "000"))
            self.assertEqual(pulse[1][1:], quiet[1][1:])

    def test_general_residues(self):
        for a in range(18):
            for b in range(18):
                raw = "01000101" + source("1"*a, "1"*b)
                self.assertEqual(follow(raw)[1], b % 3 != (a+1) % 3)

    def test_bad_setup(self):
        with self.assertRaises(ValueError):
            layout(-1, "", "")
        with self.assertRaises(ValueError):
            layout(1, "2", "")


@skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
class LeverPhysical(TestCase):
    def test_the_only_differences(self):
        plan = layout(0, "0", "1")
        s, t = plan.build(), layout(1, "0", "1").build()
        j = plan.launch
        self.assertEqual((s.start, s.left, s.right), (t.start, t.left, t.right))
        self.assertEqual(len(s.data), 604+29700*len(plan.bits)+5304*(len(plan.right)-1))
        for i, b in enumerate(plan.bits):
            end = j-i*WIDTH-s.start
            self.assertEqual(s.data[end-WIDTH:end], BLOCKS[int(b)])
        self.assertEqual([s.start+i-j for i, (a, b) in enumerate(zip(s.data, t.data)) if a != b],
                         [76, 77, 79, 80, 82])
        self.assertEqual("".join(str(s[j+i]) for i in PINS), plan.tape[:8])
        a, b = (list(row.cone(j+70, j+90, 1))[1] for row in (s, t))
        self.assertEqual([i+70 for i, (x, y) in enumerate(zip(a, b)) if x != y], [83])

    def test_single_written_cell(self):
        a, b = (replay(setting, "0", "1") for setting in (0, 1))
        self.assertEqual((a.command, a.edit, b.edit), (76, (1, 20693), (1, 20693)))
        self.assertEqual((a.first_hit, b.edited_hit), (136374, 136374))
        self.assertIsNone(a.edited_hit)
        self.assertIsNone(b.first_hit)
        self.assertEqual((a.written, b.written), ("100", "000"))

    def test_false_control(self):
        for u, v in (("", ""), ("1", "1"), ("1", "0")):
            z = replay(0, u, v)
            self.assertIsNone(z.first_hit)
            self.assertIsNone(z.edited_hit)


if __name__ == "__main__":
    main()
