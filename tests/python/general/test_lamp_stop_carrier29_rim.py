from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim as rim
from research.general.orbits.orbits import EXE


class Carrier29Rim(TestCase):
    def test_mark(self):
        idle = rim.west(0)
        self.assertEqual(len(idle), 16994)
        cycle = idle + idle[:13]
        self.assertEqual([i for i in range(len(idle))
                          if cycle.startswith(rim.TAG[::-1], i)], [293])

    def test_load(self):
        bits = "11001"
        x, y = rim.board(bits), rim.board(bits, False)
        self.assertEqual((x.start, len(x.right)), (2, 35))
        self.assertEqual(x.left, y.left)
        self.assertEqual([2+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [5421+715*len(bits)])
        for code in (rim.double, rim.wire):
            a, b = rim.board(code("")), rim.board(code(bits))
            self.assertEqual(a.left, b.left)
            self.assertEqual(a.right, b.right)
            self.assertEqual((len(a.data)-len(b.data)) % 35, 0)
        with self.assertRaises(ValueError):
            rim.board("2")

    def test_table(self):
        for n in (0, 35, 70, 71, 140):
            for k in range(n+1):
                bits = "1"*k + "0"*(n-k)
                e = rim.predict(bits*2)
                self.assertEqual(rim.decode(n, e.position, e.value), k % 70)
                for b in (False, True):
                    s = rim.predict(rim.straight(bits, b))
                    self.assertEqual(s, (61235+142984*n+8497*k, 0, b ^ (k % 2)))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_detector(self):
        for bits in ("", "0", "1", "1010", "1011100"):
            with self.subTest(bits=bits):
                event = rim.observe(bits)
                self.assertEqual(event.event, rim.predict(bits))
                row = rim.observe(bits*2)
                self.assertEqual(row.event, rim.predict(bits*2))
                self.assertEqual(rim.decode(len(bits), row.event.position, row.event.value),
                                 bits.count("1"))
        quiet = rim.observe("1010", False, ticks=34000)
        self.assertEqual(quiet[1:], (None, None, None))
        active = rim.observe("1010", ticks=34000)
        self.assertIsNotNone(active.short)
        self.assertIsNotNone(active.vertical)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_pin(self):
        for b in (False, True):
            event = rim.observe(rim.straight("", b), single=True).event
            self.assertEqual(event, (61235, 0, int(b)))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_later_edit(self):
        for bits in ("1010", "1110"):
            base = rim.observe(bits)
            edited = rim.observe(bits, index=3)
            self.assertEqual(edited.event, rim.predict(bits, 1))
            self.assertNotEqual(base.event, edited.event)


if __name__ == "__main__":
    main()
