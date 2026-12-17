import os
import unittest

from research.cyclic.scan.cyclic_scan import next_tape
from research.cyclic.scan_count.cyclic_scan_count import Layout, date, literals, replay, seed, width
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, PIN
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class CountTest(unittest.TestCase):
    def test_every_short_source(self):
        for v in words(8):
            m = (len(v)+1)//2
            phase, first = next_tape(v)
            _, second = next_tape(first, phase)
            for k in (0, 1, 6):
                data = literals(v, k)
                self.assertEqual(len(data), width(m, k))
                self.assertEqual(data.count("1") < m+1, not second)
                if not second:
                    self.assertEqual(2*data.count("1"), len(first))
                    self.assertEqual(date(m, k, data.count("1")), date(m, k)+663*len(first))

    def test_all_empty_dates_and_live_control(self):
        for m in range(1, 16):
            for k in (0, 1, 3):
                g = Layout(m, k)
                for b in range(m+1):
                    self.assertEqual(literals("01"*b+"00"*(m-b), k).count("1"), b)
                self.assertEqual(literals("10"+"00"*(m-1), k).count("1"), m+1)
                for i in range(k+1):
                    self.assertLess(g.write(i), g.arrive(i, 0))
                    self.assertLess(g.arrive(i, m-1)+940, g.end(i))
                    if i:
                        self.assertEqual(g.end(i-1)+6183, g.write(i))
                self.assertEqual(g.end(k), date(m, k))
                self.assertEqual(g.head(k), -516 if k else -518)

    def test_empty_and_invalid(self):
        z = replay("", 2, backend="python")
        self.assertEqual((z.spatial, z.vertical, z.empty_command), (1224, 1266, 0))
        with self.assertRaises(ValueError):
            seed("01", -1)
        with self.assertRaises(ValueError):
            literals("012", 2)
        with self.assertRaises(ValueError):
            replay("", 2, force=1)
        with self.assertRaises(ValueError):
            replay("", 0, force=0)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_same_exterior_and_alarm(self):
        rows = [seed(v, 0) for v in ("00", "01", "10", "11")]
        self.assertEqual(len({(x.start, x.left, x.right, len(x.data)) for x in rows}), 1)
        self.assertEqual(sum(i != j for i, j in zip(rows[0].data, rows[1].data)),
                         sum(i != j for i, j in zip(*BLOCKS)))
        for v, t, u in (("00", 158304, 2), ("01", 159630, 4), ("10", None, None)):
            z = replay(v)
            self.assertEqual((z.spatial, z.empty_command), (t, u))
            self.assertEqual(z.vertical, None if t is None else t+42)

        for v, i in (("01", 0), ("10", 1)):
            z = replay(v, force=i)
            self.assertEqual(z.contacts, "0"*(i+1))
            self.assertEqual(z.edit, (date(1, 0, i)-1020, 149))
            self.assertEqual((z.spatial, z.vertical), (z.edit[0]+1020, z.edit[0]+1062))

    @unittest.skipUnless(os.getenv("COUNT_FULL") and EXE.is_file() and PIN.is_file(),
                         "set COUNT_FULL=1 and build the replay tools")
    def test_subsequent_scans(self):
        for v, tape, times in (("011", "0011", ["0011"]*3),
                               ("1011", "11001100", ["111100"]+["11001100"]*2)):
            z = replay(v, 2)
            self.assertEqual([a.read for a in z.readings], times)
            self.assertEqual(z.printed, tape)
            self.assertIsNone(z.vertical)
        for b in range(3):
            z = replay("01"*b+"00"*(2-b), 1)
            self.assertEqual([a.tape for a in z.readings], ["00"*b, ""])
            self.assertEqual(z.spatial, 629544+1326*b)


if __name__ == "__main__":
    unittest.main()
