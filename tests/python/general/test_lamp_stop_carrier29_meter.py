from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_meter as lib
from research.general.orbits.orbits import EXE


class Carrier29Meter(TestCase):
    def test_load(self):
        self.assertEqual([lib.tap(i) for i in range(9)], [3, 8, 9, 12, 15, 16, 18, 22, 24])
        for n in (0, 19, 20, 28, 29, 30, 71, 3103):
            for i in range(10):
                m = lib.slots(i, n)
                self.assertTrue(n <= m < n + 29*(1 << i))
                self.assertEqual((23+5*m) % 29, 2)
                self.assertEqual((8+488*m) % (29*(2 << i)), 0)
        x = lib.board("1001", 2, 0)
        y = lib.board("1001", 2, 1)
        z = lib.board("1101", 2, 0)
        self.assertEqual(x.data[1:], y.data[1:])
        self.assertEqual(x.data[0]+y.data[0], "01")
        self.assertEqual((x.start, x.right, x.left), (z.start, z.right, z.left))
        self.assertEqual(x.data[:11], z.data[:11])
        with self.assertRaises(ValueError):
            lib.board("110", -1, 0)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_all_counts(self):
        for k in range(17):
            bits = "1"*k+"0"*(17-k)
            with self.subTest(k=k):
                raw = lib.observe(bits, 3, 0)
                self.assertEqual(raw.marker, "2121")
                self.assertEqual(raw.arrival, 6+19*488+29*k)
                self.assertEqual(raw.decoded, k % 16)
                self.assertEqual(raw.edge, int("1" in raw.gate[1:]))
                edit = lib.observe(bits, 3, 0, index=k)
                self.assertEqual(edit.marker, "2121")
                self.assertEqual(edit.arrival, raw.arrival+29)
                self.assertEqual(edit.decoded, (k+1) % 16)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_write(self):
        for i in range(4):
            for k in (0, 1, 2):
                bits = "1"*(k << i) + "0"
                with self.subTest(i=i, k=k):
                    a = lib.observe(bits, i, 0)
                    b = lib.observe(bits, i, 1)
                    c = lib.observe(bits, i, 0, invert=True)
                    self.assertEqual(a.gate[1:], str(k % 2)+"0")
                    self.assertEqual(a.gate[1:], b.gate[1:])
                    self.assertEqual((a.edge, b.edge), (k % 2, k % 2))
                    self.assertNotEqual(a.after, b.after)
                    self.assertNotEqual(a.after, c.after)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_live_carry(self):
        for payload in (0, 1):
            for bits in ("1011", "1011"+"1"*8):
                a = lib.observe(bits, 2, payload)
                b = lib.observe(bits, 2, payload, index=1)
                c = lib.observe("1111"+bits[4:], 2, payload)
                self.assertEqual((a.decoded, b.decoded), (3, 4))
                self.assertEqual((a.edge, b.edge), (0, 1))
                self.assertEqual((a.after, b.after), (payload, payload ^ 1))
                self.assertEqual(b, c)


if __name__ == "__main__":
    main()
