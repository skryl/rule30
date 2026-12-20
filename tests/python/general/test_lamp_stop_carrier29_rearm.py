from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rearm as lib
from research.general.orbits.orbits import EXE


def outputs(h, op):
    return "".join(str((i >> ((h == 0)+2*(op == "b"))) & 1) for i in range(16))


class Carrier29Rearm(TestCase):
    def test_geometry(self):
        script = "01abZP"
        a = lib.board("0000", script)
        b = lib.board("1111", script)
        size = 715*2+1008*2+586+951
        self.assertEqual(len(lib.program(4, script)), size)
        self.assertEqual(a.start, -1-715*4-size)
        self.assertEqual(a.data[:size], b.data[:size])
        self.assertNotEqual(a.data, b.data)
        self.assertEqual(a.left, "0")
        self.assertEqual(len(a.right), 35)
        self.assertEqual(a.right, b.right)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_steps(self):
        for script in ("", "0PZ0Zb1Pa", "PZ1Z0Z1P0PZ", "b11bZ11a0P", "ZZZPPZZP", "1Z0P10101ZP"):
            for bits in ("", "0", "01", "1001", "111111", "1010111101"):
                with self.subTest(bits=bits, script=script):
                    r = lib.observe(bits, script)
                    h = tuple(lib.execute(bits, script))
                    self.assertEqual(r.registers, h)
                    self.assertEqual(r.flags, "".join(str(int(x > 0))
                                                     for x, op in zip(h[1:], script) if op in "01"))
                    self.assertEqual(r.reads, tuple(outputs(x, op)
                                                    for x, op in zip(h, script) if op in "ab"))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_edit_generated_flag(self):
        for prefix, bits in (("", "000"), ("PZ", "1101"), ("1Z", "")):
            for polarity in "PZ":
                with self.subTest(prefix=prefix, polarity=polarity):
                    code = prefix+"0"+polarity+"bZab1Pa"
                    other = prefix+"1"+polarity+"bZab1Pa"
                    r = lib.observe(bits, code, index=len(prefix))
                    ordinary = lib.observe(bits, code)
                    self.assertNotEqual(ordinary.reads[:3], r.reads[:3])
                    self.assertEqual(ordinary.reads[-1], r.reads[-1])
                    self.assertEqual(r.registers, tuple(lib.execute(bits, other)))
                    self.assertEqual(r.reads, lib.observe(bits, other).reads)


if __name__ == "__main__":
    main()
