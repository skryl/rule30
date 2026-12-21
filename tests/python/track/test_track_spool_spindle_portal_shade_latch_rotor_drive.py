from itertools import product
from unittest import TestCase

from research.track.spool.spindle_portal_shade_binary import record
from research.track.spool.spindle_portal_shade_latch_rotor import state
from research.track.spool.spindle_portal_shade_latch_rotor_control import compile_map
from research.track.spool.spindle_portal_shade_latch_rotor_drive import install, replay


class DriveTest(TestCase):
    def test_marker(self):
        for data, flag in product(("", "1", "11", "111"), (0, 1)):
            mask = 0x0f
            drive = install(data, flag, "APAA", mask)
            for flip in (False, True):
                _, words, b, visits, last = replay(drive, 12, flip=flip)
                self.assertEqual(int(b), (mask >> state(words[-1])) & 1)
                bit = int(b) ^ flip
                self.assertEqual(visits, str(bit)*12)
                self.assertEqual(last.index("0"), bit*12)

    def test_supply(self):
        for code, m in [("", 0), ("P", 1), ("PA", 1), ("A"*17, 0), ("PAP", 2)]:
            drive = install("0"*m, 0, code, 0xff)
            self.assertEqual(drive.tick % 15, 4)
            self.assertEqual((drive.row.left, drive.row.right), (record("0")[::-1], "0"))
            self.assertEqual(1-drive.row.start, drive.ray+713*((drive.tick+119)//120))
            self.assertEqual(replay(drive, 2)[3], "11")
            self.assertEqual(replay(drive, 6)[3], "111111")

    def test_flag_alignment(self):
        y = [install("110", flag, "APAA", 0x10) for flag in (0, 1)]
        self.assertEqual(y[0].decision, (2055, -913))
        self.assertEqual(y[0].decision, y[1].decision)
        self.assertEqual(y[0].row.start, y[1].row.start)
        self.assertEqual(y[0].row.data[-(22+713*3):], y[1].row.data[-(22+713*3):])
        self.assertEqual(y[0].row.left, y[1].row.left)
        for i, drive in enumerate(y):
            self.assertEqual(replay(drive, 16)[3], str(i)*16)

    def test_tables(self):
        f = "35476102"
        code = compile_map(f)
        for b, q in ((0, 2), (1, 7)):
            d = install("110", b, code, 1 << 2)
            _, words, decision, visits, last = replay(d, 3)
            self.assertEqual(state(words[0]), q)
            self.assertEqual(state(words[len(code)]), int(f[q]))
            self.assertEqual(int(decision), b)
            self.assertEqual(visits, str(b)*3)
            self.assertEqual(last.index("0"), 3*b)

    def test_scalar(self):
        d = install("", 1, "AP", 0x80)
        for flip in (False, True):
            self.assertEqual(replay(d, 4, flip=flip)[1:],
                             replay(d, 4, flip=flip, backend="scalar")[1:])
