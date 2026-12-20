from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_select as lib
from research.general.orbits.orbits import EXE


class Carrier29Select(TestCase):
    def test_codes(self):
        for table, script in lib.CODES.items():
            self.assertEqual(list(lib.reg.schedule(0, script))[-1],
                             (6+lib.TICKS, 2+lib.WIDTH))
            for h in range(10):
                self.assertEqual(tuple(lib.reg.execute("1"*h, script))[-1],
                                 int(table[min(h, 2)]))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_table(self):
        for table in lib.CODES:
            for bits in ("", "00100", "110", "1111011"):
                with self.subTest(table=table, bits=bits):
                    _, raw = lib.observe(bits, [table])
                    self.assertEqual(raw, str(1-int(table[min(bits.count("1"), 2)])))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_address_flip(self):
        for a, bits in (("011", "000"), ("101", "010"), ("010", "1011")):
            with self.subTest(a=a, bits=bits):
                code = lib.CODES[a]+"0"+lib.CODES["100"]
                old = lib.reg.observe(bits, code)
                new = lib.reg.observe(bits, code, index=4)
                self.assertEqual(old.registers[:5], new.registers[:5])
                self.assertEqual(old.registers[4:6], (0, 0))
                self.assertEqual(new.registers[4:6], (0, 1))
                self.assertEqual((old.registers[-1], new.registers[-1]), (1, 0))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_cascade(self):
        tables = ("101", "010", "100", "111", "001")
        for bits in ("000", "010", "101"):
            h = bits.count("1")
            expected = ""
            for table in tables:
                h = int(table[min(h, 2)])
                expected += str(1-h)
            self.assertEqual(lib.observe(bits, tables)[1], expected)


if __name__ == "__main__":
    main()
