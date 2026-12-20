from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_counter as lib
from research.general.orbits.orbits import EXE


class Carrier29Counter(TestCase):
    def test_install(self):
        for k in range(29):
            a, b = (lib.slot(x, k) for x in (0, 1))
            self.assertEqual((len(a), len(b)), (715, 715))
            self.assertNotEqual(a[-60], b[-60])
        a, b = lib.board("1101", False), lib.board("1101")
        self.assertEqual(a.right, b.right)
        self.assertEqual((a.start, a.left, len(a.right)), (-2861, "0", 35))
        self.assertEqual([i for i in range(-2870, 180) if a[i] != b[i]], [lib.TRIGGER])
        c = lib.board("1001", False)
        changed = [i for i in range(-2870, 180) if a[i] != c[i]]
        self.assertTrue(changed)
        self.assertTrue(all(lib.port(1) <= -i < lib.port(2) for i in changed))
        with self.assertRaises(ValueError):
            lib.event("101", 0)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_register(self):
        for n in range(4):
            for bits in map("".join, product("01", repeat=n)):
                with self.subTest(bits=bits):
                    idle = lib.observe(bits, False)
                    self.assertEqual((idle.data, idle.first), ("1"*n, None))
                    active = lib.observe(bits)
                    self.assertEqual((active.before, active.data), ("1"*n, bits))
                    self.assertEqual((active.first, active.marker), (lib.date(bits), "2121"))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_intervention(self):
        bits = "001101010010110"
        for i, b in enumerate(bits):
            if b == "0":
                with self.subTest(index=i):
                    edited = lib.observe(bits, index=i)
                    self.assertEqual((edited.before, edited.data), ("1"*len(bits), bits))
                    self.assertEqual((edited.first, edited.marker), (lib.date(bits)+29, "2121"))


if __name__ == "__main__":
    main()
