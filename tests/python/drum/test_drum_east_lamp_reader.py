import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_lamp.drum_east_lamp import compile_inputs
from research.drum.east_lamp_reader.drum_east_lamp_reader import MARKS, coupled, mixed, path, read, scan, tables, verify_marks
from research.general.orbits.orbits import EXE


class ReaderTests(unittest.TestCase):
    def test_slow_path(self):
        self.assertEqual(path(0), -12)
        self.assertEqual(path(7247), -3356)
        self.assertEqual(path(15827), -7316)
        self.assertEqual({path(t+1)-path(t) for t in range(39)}, {0, -1})
        for t in range(26):
            self.assertEqual(path(t+13), path(t)-6)
            self.assertEqual(path(t+8580), path(t)-3960)

    def test_markers(self):
        self.assertEqual(len(MARKS), 6)
        self.assertEqual(verify_marks(), 440)
        self.assertIsNone(read("0"*125))
        for marker, (mode, f) in MARKS.items():
            bits = f"{marker:045b}"[::-1] + "0"*80
            self.assertEqual((read(bits).mode, read(bits).polarity), (mode, f))
            for i in range(45):
                altered = bits[:i]+str(1-int(bits[i]))+bits[i+1:]
                self.assertIsNone(read(altered))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            read("0"*124)
        with self.assertRaises(ValueError):
            scan(())
        with self.assertRaises(ValueError):
            coupled("01", "1")
        with self.assertRaises(ValueError):
            coupled("01", "1x")
        with self.assertRaises(ValueError):
            mixed("00", ("copy", "bad"))
        with self.assertRaises(ValueError):
            compile_inputs(2, None, (), "auto", ("PQ",))
        with self.assertRaises(ValueError):
            tables("10", "00", (0xe8,))
        with self.assertRaises(ValueError):
            tables("1", "0", (256,))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_every_tick(self):
        program = (12, "L", 3, "u", "P", "Q", 4)
        _, through, seen, ports = scan(program, 0, 1, waits=(0, 0, 1, 0, 1, 0, 0), right="1101")
        self.assertEqual((through, ports), (75107, "0011101"))
        self.assertEqual([t for t, _ in seen], [15827, 36887, 45467, 57947])
        self.assertEqual([r.value for _, r in seen], [0, 1, 1, 0])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_coupled(self):
        self.assertEqual(coupled("010", "101")[1:],
                         (58727, "PupvqV", ((15827, 1, 1), (32987, 1, 0), (50147, 0, 1)), "101000"))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_control_influence(self):
        for a, b in itertools.product(range(2), repeat=2):
            with self.subTest(a=a, b=b):
                _, _, low_code, low, _ = coupled("01", "00", a, b, right="1001")
                _, _, high_code, high, _ = coupled("01", "10", a, b, right="1001")
                self.assertEqual(low_code[0], high_code[0])
                self.assertEqual(low[0][1], high[0][1])
                self.assertEqual(low[1][1] ^ high[1][1], low[0][1])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_independent_tables(self):
        _, through, _, reports, ports = tables("10", "01", (0xe8, 0x96), a=1, b=0)
        self.assertEqual(through, 93047)
        self.assertEqual(reports, ((41567, 1, 0), (84467, 0, 1)))
        self.assertEqual(ports[3::5], "10")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_archive_all_signs(self):
        data = "01011"
        code = mixed(data, ("rear",)*len(data))
        _, _, seen, ports = scan(code, literals=data)
        self.assertEqual("".join(code), "PpPpQ")
        self.assertEqual([t for t, _ in seen], [7247+8580*j for j in range(len(data))])
        self.assertEqual("".join(str(r.literal) for _, r in seen), data)
        self.assertEqual("".join(str(r.value) for _, r in seen), ports)
        self.assertEqual(ports, "10011")


if __name__ == "__main__":
    unittest.main()
