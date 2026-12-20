import unittest

from research.general.lamp_stop import meter_stationary as arithmetic
from research.general.orbits.orbits import EXE


class MeterStationary(unittest.TestCase):
    def test_pins(self):
        ops = ("00.", "10-", "11+", "01.")
        base = arithmetic.board(ops, "0000")
        pins = arithmetic.board(ops, "1111")
        self.assertEqual([j for j in range(-30, 4000) if base[j] != pins[j]],
                         [831+856*i for i in range(4)])

    def test_tails_and_ignored_slots(self):
        self.assertEqual(arithmetic.check(("11+",), "0", backend="python")[1], None)
        for op in ("10+", "11-", "00."):
            _, hit, _ = arithmetic.check((op,), "1", backend="python")
            self.assertEqual(arithmetic.check((op, "01."), "11")[1], hit)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for longer scripts")
    def test_arbitrary_signed_corrections(self):
        ops = ("00+", "11-", "01.", "10-", "10+", "01-", "11+")
        for k in range(len(ops)-1):
            arithmetic.check(ops, "0"*(len(ops)-1)+"1", change=k)
        self.assertIsNone(arithmetic.check(ops, "0"*len(ops))[1])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for longer scripts")
    def test_unbounded_span_family(self):
        m = 9
        ops = ("10+",)*(m+1)
        pattern = "0"*m+"1"
        _, (ordinary, bit), pins = arithmetic.check(ops, pattern)
        self.assertEqual((ordinary, bit), (1402+1440*m, 1))
        self.assertTrue(all(not p.bit for p in pins))
        for k in (0, 3, 8):
            _, (edited, bit), changed = arithmetic.check(ops, pattern, change=k)
            self.assertEqual((edited-ordinary, bit), (30*(k+1)-10, 0))
            self.assertEqual([p.bit for p in changed], [0]*(m-k)+[1]*k)


if __name__ == "__main__":
    unittest.main()
