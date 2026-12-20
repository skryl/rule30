from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_packet as lib
from research.general.orbits.orbits import EXE


@skipUnless(EXE.is_file(), "build orbit_fast")
class Carrier29Packet(TestCase):
    def test_joint(self):
        for i in (1, 2, 3):
            j = lib.meter.tap(i)
            for k in (0, 1, 2):
                bits = "1"*(k << i) + "0"
                for payload in (0, 1):
                    for suppress in (False, True):
                        with self.subTest(i=i, k=k, b=payload, edit=suppress):
                            r = lib.read(bits, i, payload, suppress=suppress)
                            self.assertEqual((r.age, r.digit), (j//2+2, k % 2))
                            self.assertEqual((r.marker[0], r.marker[2]), ("1", "0"))
                            if j % 2:
                                expected = r.digit ^ (((j-5)//2) % 2) ^ (not suppress)
                            else:
                                expected = r.payload ^ (j % 4 == 2) ^ (not (suppress or r.digit))
                            self.assertEqual(r.after, expected)

    def test_checks(self):
        with self.assertRaises(ValueError):
            lib.read("01", 2, 0)
        with self.assertRaises(ValueError):
            lib.read("01", 0, 0)


if __name__ == "__main__":
    main()
