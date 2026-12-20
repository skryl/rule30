"""Exact unary commands, raw answer bits and stationary arithmetic alarms."""

import unittest

from research.general.lamp_stop import borrow_toggle_read as read, borrow_toggle_write as write
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Write(unittest.TestCase):
    def test_frontiers(self):
        for code in ("", "1", "R0F", "HF0R1R"):
            a, b = (write.install(code, s) for s in (0, 1))
            self.assertEqual(a.data[:-24], b.data[:-24])
            self.assertEqual((a[-19], b[-19]), (0, 1))
            self.assertEqual((a.start, a.left, a.right), (-23-1152*len(code), "10", "0"))

    def test_independent_control_and_data(self):
        code = "HF01R"
        for s in (0, 1):
            out = write.replay(code, s, extra=200, east="110010", backend="python")
            self.assertEqual(out.reset, "00110")
            self.assertEqual(out.data, "01011")
            self.assertEqual(out.retained, f"{s}{s}000")
            self.assertEqual(out.register, f"{s}{s}{1-s}011")
            self.assertEqual(out.reports, (1248,))

    def test_empty_and_illegal(self):
        self.assertEqual(write.replay("", 1, extra=50).register, "1")
        for code, state in (("A", 1), ("1", 2)):
            with self.assertRaises(ValueError):
                write.install(code, state)
        for args in ((0, 1, 0), (2, 0, -1), (-1, 0, 0)):
            with self.assertRaises(ValueError):
                write.block(*args)
        with self.assertRaises(ValueError):
            write.replay("HF", extra=-1)

    def test_same_checks_as_toggle(self):
        code = "HRFFH"
        self.assertEqual(write.replay(code).reports, read.replay(code, closed=True).reports)

    def test_erasure(self):
        # At tick 144 the complete western half-line has forgotten the old
        # value. Check a long interval and both possible payloads.
        for value in "01":
            rows = [write.install(value+"F", s) for s in (0, 1)]
            self.assertEqual(*[sample(row, [(144, -300, 301)])[1] for row in rows])

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_mixed_computation(self):
        for s in (0, 1):
            for width, a, b in ((0, 0, 0), (4, 8, 7), (8, 173, 107), (9, 107, 173)):
                code = write.block(width, a, b) + "R" + write.block(width, b, a, subtract=True) + "R"
                out = write.replay(code, s, extra=1024, east="10110")
                modulus = 1 << width
                carry, low = divmod(a+b+s, modulus)
                borrow, diff = divmod(b-a-carry, modulus)
                self.assertEqual(int(out.plus[:width][::-1] or "0", 2), low)
                self.assertEqual(int(out.minus[width+1:-1][::-1] or "0", 2), diff)
                self.assertEqual(out.register[width:width+2], str(carry)*2)
                self.assertEqual(out.register[-2:], str(-borrow)*2)
                self.assertEqual(out.reports, (288*width+96,)*carry + (576*width+384,)*(-borrow))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_serial_letters_and_sum_reuse(self):
        for sub in (False, True):
            code = write.block(5, 19, 22, subtract=sub, serial=True)+"R"
            out = write.replay(code, 1, extra=200, east="011001")
            self.assertEqual(out.data[:-1:4], "11001")
            self.assertEqual(out.data[1:-1:4], "01101")
            self.assertEqual(out.data[3:-1:4], str(int(sub))*5)
            expected = 19-22-1 if sub else 19+22+1
            self.assertEqual(int(out.register[2:-1:4][::-1], 2), expected % 32)
            self.assertEqual(out.reports, (5856,))
            for slot in range(2, 20, 4):
                if code[slot] == "F":
                    self.assertEqual(out.pins[slot], out.register[slot])

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_generated_answer_controls_report(self):
        code = write.block(8, 170, 175, subtract=True, serial=True)+"R"
        normal = write.replay(code, extra=1024)
        edited = write.replay(code, extra=1024, flip=(4174, -10))
        self.assertEqual(normal.data, edited.data)
        self.assertEqual(normal.reset, edited.reset)
        self.assertEqual(normal.pins[14], "1")
        self.assertEqual(normal.register[2:-1:4], "11011111")
        self.assertEqual(edited.register[2:-1:4], "11010000")
        self.assertEqual(normal.reports, (9312,))
        self.assertEqual(edited.reports, ())
