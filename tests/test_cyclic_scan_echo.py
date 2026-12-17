import unittest

from research.cyclic.scan.cyclic_scan import PIN
from research.cyclic.scan_echo.cyclic_scan_echo import floor_at, fresh, prepare, replay, tap
from research.general.orbits.orbits import EXE


class EchoTest(unittest.TestCase):
    def test_geometry(self):
        for k in range(1, 20):
            for m in range(1, 9):
                n = (k+1)*m
                self.assertLess(tap(n, m-1)+940, fresh(n, m))
                self.assertEqual(floor_at(n, n)+113, 213+14297*n)
                for j in range(1, k+1):
                    t = tap(n, j*m)+2
                    self.assertEqual((t % 17, t-fresh(n, j*m)), (12, 17))
                    self.assertLess(tap(n, (j+1)*m-1)+11, floor_at(n, (j+1)*m))
                    self.assertEqual(floor_at(n, j*m)+371, fresh(n, j*m))

    def test_empty_and_invalid(self):
        z = replay("", 3, backend="python")
        self.assertEqual(z.report, 1266)
        self.assertEqual([c.tape for c in z.readings], [""]*4)
        self.assertEqual(replay("", 2, meter=True, backend="python").report, 8731)
        with self.assertRaises(ValueError):
            prepare("1", -1, False)
        with self.assertRaises(ValueError):
            replay("01", 2, delete=True)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_empty_live_and_odd(self):
        z = replay("0101", 1)
        self.assertEqual([c.read for c in z.readings], ["0000", ""])
        self.assertEqual(z.report, 1266+14297*4)
        z = replay("011", 2)
        self.assertEqual([c.read for c in z.readings], ["0011"]*3)
        self.assertEqual([c.site for c in z.readings], [-56306, -28152, 0])
        self.assertEqual(z.readings[-1].dates, (72195, 72200, 72201, 72202))
        self.assertIsNone(z.report)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_live_rewrites(self):
        z = replay("1011", 3)
        self.assertEqual([c.tape for c in z.readings], ["111100"]+["11001100"]*3)
        self.assertEqual(z.printed, "11001100")
        self.assertIsNone(z.report)
        d = replay("1011", 3, delete=True)
        self.assertEqual(d.edit, (16330, -84458))
        self.assertEqual(d.printed, "1100")
        for c in d.readings[1:]:
            self.assertEqual((c.tape, c.read), ("1100", "1100"))

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_delete_odd(self):
        z = replay("011", 2, delete=True)
        self.assertEqual(z.edit, (15888, -56306))
        self.assertEqual([c.read for c in z.readings[1:]], ["", ""])
        self.assertEqual(z.printed, "")


if __name__ == "__main__":
    unittest.main()
