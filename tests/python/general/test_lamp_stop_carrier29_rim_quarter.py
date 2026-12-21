from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_quarter as q
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import EXE


class TwoDigits(TestCase):
    def test_clock(self):
        self.assertEqual(len(q.driver()), 9219)
        for d in (0, 1):
            a = int(q.phase(d), 2)
            for j in range(58):
                trit = int(q.rim.MODE[(11+j) % 58])
                a ^= (a << 1) | (a << 2) | ((1 << trit)-1)
                a %= 1 << 498
            self.assertEqual(a, int(q.phase(1-d), 2))
        self.assertNotEqual(q.phase(0), q.phase(1))
        with self.assertRaises(ValueError):
            q.phase(2)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_retained(self):
        for k in (*range(9), 27):
            for d in (0, 1):
                result = q.observe("0"+"1"*k, d, Banks("111", "001"))
                half = (k+1)//2
                self.assertEqual(result.corrected_half, half)
                self.assertEqual((result.lag, result.digit), divmod(half+d, 2))
                self.assertEqual(result.gate, k+2*d >= 3)
                self.assertEqual(result.assigned, 3 if result.gate else 1)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_intervention(self):
        for bits, d in (("00", 1), ("01", 1), ("11", 0), ("111", 0), ("1"*21, 1)):
            bank = Banks("011", "000")
            natural = q.observe(bits, d, bank)
            changed = q.observe(bits, d, bank, edit=True)
            self.assertEqual(natural[1:-1], changed[1:-1])
            self.assertEqual(changed.assigned, 2-natural.assigned)


if __name__ == "__main__":
    main()
