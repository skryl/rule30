import unittest
from itertools import product

from research.general.lamp_stop import meter_overflow_station as m
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Station(unittest.TestCase):
    def test_arbitrary_east(self):
        script = "RFR0R1R"
        x = m.contact.launch(script)
        self.assertEqual(x.start, -411-1152*len(script))
        self.assertEqual(x.start+len(x.data), 7)
        for bit, east in product((0, 1), ("0", "1", "011101101")):
            r = m.contact.replay(m.contact.install(script, bit, right=east), script, extra=1100)
            self.assertEqual(r.register, "11000011" if bit else "00110011")
            self.assertEqual(r.reports, (193, 1921) if bit else (769, 1921))

    def test_stationary_reads(self):
        script = "RRRR"
        for mode, invert in m.meter_overflow.CHOICES:
            blank = m.install(0, script, mode, invert)
            for k in range(8):
                with self.subTest(mode=mode, invert=invert, k=k):
                    x = m.install(k, script, mode, invert)
                    self.assertEqual((x.start, x.left, x.right), (blank.start, "10", m.three.EAST))
                    diff = [i+x.start for i, (a, b) in enumerate(zip(blank.data, x.data,
                                                                   strict=True)) if a != b]
                    self.assertEqual(diff, [12-2*i for i in (2, 1, 0) if k >> i & 1])
                    expected = int((k == 7) if mode == "wrap" else (3 <= k <= 6)) ^ invert
                    start = 222 if mode == "wrap" else 223
                    hits = tuple(start+288*i for i in range(4))
                    for high, contact in ((False, False), (True, False), (False, True)):
                        r = m.replay(k, script, mode, invert, flip_high=high,
                                     flip_contact=contact, extra=700)
                        self.assertEqual((r.operand, r.generated), (k, (k+1) % 8))
                        self.assertEqual(r.contact, expected ^ high)
                        self.assertEqual(r.register, str(expected ^ high ^ contact)*5)
                        self.assertEqual(r.reports, hits if (expected ^ high ^ contact) else ())

    def test_two_registered_machines(self):
        for high in (False, True):
            r = m.replay(7, "RFR", flip_high=high, reuse=True)
            self.assertEqual((r.next_input, r.next_output), (4, 5) if high else (0, 1))
            self.assertEqual(r.reports, (798,) if high else (222,))

    def test_serial_borrow(self):
        script = m.contact.write.block(3, 5, 5, subtract=True, serial=True)+"R"
        for k in (6, 7):
            d = int(k == 7)
            r = m.replay(k, script)
            self.assertEqual(r.register[2:12:4], str(d)*3)
            self.assertEqual(r.controls[2:12:4], str(d)*3)
            self.assertEqual(r.reports, (3678,) if d else ())
            for n in range(3):
                r = m.replay(k, script, flip_control=4*n+2)
                self.assertEqual(r.controls[2:12:4], str(d)*(n+1)+str(1-d)*(2-n))
                self.assertEqual(r.reports, () if d else (3678,))

    def test_serial_threshold(self):
        for sub, a, b in ((False, 3, 4), (True, 4, 4), (False, 6, 5), (True, 1, 4)):
            script = m.contact.write.block(3, a, b, subtract=sub, serial=True)+"R"
            for k in (3, 7):
                d = int(k == 7)
                r = m.replay(k, script)
                total = a-b-d if sub else a+b+d
                self.assertEqual(r.register[2:12:4], f"{total % 8:03b}"[::-1])
                self.assertEqual(r.reports, () if total in range(8) else (3678,))


if __name__ == "__main__":
    unittest.main()
