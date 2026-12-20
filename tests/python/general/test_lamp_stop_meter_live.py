import unittest
from itertools import product

from research.general.lamp_stop import meter_live as m
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Live(unittest.TestCase):
    def test_inputs(self):
        rows = {bits: m.install(*(str(b)*2 for b in bits))
                for bits in product((0, 1), repeat=4)}
        for k in range(2):
            x = 192+706*k
            for bits, row in rows.items():
                self.assertEqual(tuple(row[x+r] for r in (470, 465, 372, -10)), bits)
        base = rows[0, 0, 0, 0]
        for j in range(21, 727):
            writers = sum(row[j] != base[j] for bits, row in rows.items() if sum(bits) == 1)
            self.assertLessEqual(writers, 1)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            m.install("0", "01", "1", "0")
        with self.assertRaises(ValueError):
            m.verify("1", "1", "1", "1", threshold=1)
        with self.assertRaises(ValueError):
            m.verify("0", "1", "1", "1", flip=0)
        with self.assertRaises(ValueError):
            m.verify("1", "1", "1", "1", threshold=-1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for gate interventions")
    def test_single(self):
        for a, b in product("01", repeat=2):
            for flip in (None, 0):
                _, actual, pins = m.verify("1", "1", a, b, flip=flip)
                c = 1-int(a)
                self.assertEqual(pins[0], m.Pin(0, 355, 494, c, c*int(b)))
                self.assertEqual(actual, (1092+10*c+30*c*(int(b) ^ (flip == 0)), c))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the parity stream")
    def test_chain(self):
        args = ("0001", "1111", "1101", "1100")
        _, actual, pins = m.verify(*args)
        self.assertEqual(actual, (4632, 0))
        self.assertEqual([r.active for r in pins], [0, 0, 1, 0])
        for k in range(4):
            _, changed, updates = m.verify(*args, flip=k)
            self.assertEqual(changed, (4602, 0) if k == 1 else actual)
            self.assertEqual(updates[-1].tick, 1759 if k == 1 else 1771)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_capped(self):
        args = ("0001", "1111", "1101")
        for b, flip, active in (("1100", None, False), ("1100", 1, True),
                                ("1011", None, True), ("1011", 1, False),
                                ("1011", 0, True)):
            _, hit, pins = m.verify(*args, b, threshold=3, flip=flip)
            self.assertEqual(hit, (5062, 1) if active else None)
            self.assertEqual(pins[2].site, 2402)
        for p in ("00000", "00001"):
            self.assertIsNone(m.verify(p, "11111", "00000", "00000", threshold=3)[1])
        a = m.close(m.install(*args, "1100"), 3)
        b = m.close(m.install("0000", "0000", "0000", "0000"), 3)
        self.assertEqual(a.data[:287-a.start], b.data[:287-b.start])
        for i in range(a.start-5, -4*m.cutoff(3)):
            self.assertEqual(a[i], int(i%2 == 0))


if __name__ == "__main__":
    unittest.main()
