from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_motion as motion

Inst = motion.flow.Inst


class PrimeMotion(TestCase):
    def test_pin(self):
        for charge, nxt in (("0000", "0101"), ("2211", "0011"), ("0120", "1100")):
            low, high = (motion.record(charge, nxt, b) for b in (0, 1))
            self.assertEqual(len(low), 5850)
            self.assertEqual([(i, x, y) for i, (x, y) in enumerate(zip(low, high)) if x != y],
                             [(1323, "0", "1")])

    @skipUnless(motion.flag.PRELOAD.is_file(), "build preload_fast to inspect the layout")
    def test_layout(self):
        program = motion.flag.tally.compile_terms(())
        ops = (Inst("x", "0122", "0110"), Inst("y", "1102", "1001"))
        boards = [motion.install(program, {"x": x, "y": y}, "0", ops)
                  for x, y in product((0, 1), repeat=2)]
        low = boards[0]
        self.assertEqual((low.origin, low.wall), (14638, 22554))
        for b in boards:
            self.assertEqual(len(b.row.data), low.wall+2*5850)
            self.assertEqual(b.row.left, low.row.left)
            self.assertEqual(b.row.right, "0")
            self.assertEqual(b.row[b.pin(2)], 0)
        for i, b in enumerate(boards):
            delta = ((i >> 1) << -low.pin(0)) | ((i & 1) << -low.pin(1))
            self.assertEqual(int(b.row.data, 2), int(low.row.data, 2)+delta)

    @skipUnless(motion.flag.EXE.is_file() and motion.flag.PRELOAD.is_file(),
                "build orbit_fast and preload_fast to replay the periodic tail")
    def test_growth(self):
        program = motion.flag.tally.compile_terms(())
        for bit in ("0", "1"):
            _, visits, edited = motion.replay(program, {}, bit, (), count=7, at=2)
            x = int(bit)
            for j, (v, e) in enumerate(zip(visits, edited, strict=True)):
                self.assertEqual(v, motion.Visit(j*x, 1-x, 0, x, 1-x))
                self.assertEqual(e.balance, min(2, j)*x+max(0, j-2)*(1-x))
                self.assertEqual(e.control, x if j >= 2 else 1-x)

    @skipUnless(motion.flag.EXE.is_file() and motion.flag.PRELOAD.is_file(),
                "build orbit_fast and preload_fast for fixed-site reversal")
    def test_reversal(self):
        program = motion.flag.tally.compile_terms(())
        for bit in ("0", "1"):
            _, visits, edited = motion.replay(program, {}, bit, (), count=9, at=0)
            for j in range(1, 9):
                self.assertEqual(visits[j].balance+edited[j].balance, j)
                self.assertNotEqual(visits[j].balance == 0, edited[j].balance == 0)

    @skipUnless(motion.flag.EXE.is_file() and motion.flag.PRELOAD.is_file(),
                "build orbit_fast and preload_fast for signed marker timing")
    def test_signed(self):
        program = motion.flag.tally.compile_terms(())
        ops = (Inst("x", "0000", "0110"), Inst("x", "1022", "1001"),
               Inst("y", "1211", "0101"))
        _, visits, edited = motion.replay(program, {"x": 1, "y": 0}, "1", ops, count=5, at=1)
        self.assertEqual([v.balance for v in visits], [0, -1, 0, 0, 1])
        self.assertEqual([v.balance for v in edited], [0, -1, -2, -2, -1])
        self.assertEqual([v.control for v in visits], [0, 1, 1, 0, 0])
        self.assertEqual([v.control for v in edited], [0, 0, 0, 0, 0])
