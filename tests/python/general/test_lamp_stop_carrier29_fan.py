from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_fan as lib
from research.general.orbits.orbits import EXE


def truth(active, bit):
    return "".join(str((i >> (active+2*int(bit))) & 1) for i in range(16))


def output(active, bits):
    return tuple(truth(active, bit) for bit in bits)


@skipUnless(EXE.is_file(), "build orbit_fast")
class Carrier29Fan(TestCase):
    def test_count(self):
        data = "00010111"
        for bits in ("", "0", "1", "00", "10", "0001", "0001001", "111111"):
            with self.subTest(prefix=bits):
                f = lib.observe(bits, data)
                self.assertEqual(f.prefix_flags,
                                 "".join(str(int("1" in bits[:i+1])) for i in range(len(bits))))
                self.assertEqual(f.nominal, output("1" not in bits, data))
                self.assertEqual(f.active, output(True, data))

    def test_raise(self):
        data = "01101001"
        for bits in ("00000", "10010"):
            for j, b in enumerate(bits):
                if b == "0":
                    with self.subTest(prefix=bits, index=j):
                        f = lib.observe(bits, data, index=j)
                        self.assertEqual(f.original, output(False, data))
                        self.assertEqual(f.active, output(True, data))

    def test_xor(self):
        data = "1010"
        for bits in ("00000", "01010"):
            a = lib.observe(bits, data)
            for j in range(len(data)):
                with self.subTest(prefix=bits, index=j):
                    b = lib.observe(bits, data, xor_at=j)
                    self.assertEqual(a.nominal[j][6], b.nominal[j][6])
                    for op in (5, 10, 7):
                        self.assertNotEqual(a.nominal[j][op], b.nominal[j][op])
                    self.assertNotEqual(a.active[j][7], b.active[j][7])


if __name__ == "__main__":
    main()
