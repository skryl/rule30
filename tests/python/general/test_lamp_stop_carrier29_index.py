from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_index as lib
from research.general.orbits.orbits import EXE


class Carrier29Index(TestCase):
    def test_independent_table_fields(self):
        a, b = "00100", "11001"
        w = lib.board(a, "101")
        v = lib.board(b, "101")
        self.assertEqual(w.data[:3024], v.data[:3024])
        d = lib.board(a, "111")
        self.assertEqual(w.data[:1008], d.data[:1008])
        self.assertNotEqual(w.data[1008:2016], d.data[1008:2016])
        self.assertEqual(w.data[2016:], d.data[2016:])

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_reuse(self):
        tables = ("01010", "11", "01100")
        for bits in ("", "1", "1110", "0000", "010001", "0111101"):
            with self.subTest(bits=bits):
                _, panels = lib.observe(bits, *tables)
                k = bits.count("1")
                for table, panel in zip(tables, panels):
                    self.assertEqual(panel.samples[:k], ("00",)*min(k, len(table)))
                    if k < len(table):
                        self.assertEqual(panel.samples[k], "10" if table[k] == "1" else "01")
                for table, a, b in zip(tables, panels, panels[1:]):
                    self.assertEqual(a.left-b.left, 290*len(table))
                    self.assertEqual(b.first-a.first, 718*len(table))


if __name__ == "__main__":
    main()
