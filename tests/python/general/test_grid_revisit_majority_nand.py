import os
import unittest

from research.general.grid_revisit import grid_revisit_majority_nand as nand
from research.general.lamp_stop.borrow_script import Op, Sub


@unittest.skipUnless(nand.store.EXE.is_file(), "requires the native orbit_fast runner")
class NandTests(unittest.TestCase):
    def test_each_pin(self):
        base = nand.direct(3, False)
        p = base.first
        self.assertEqual(base.base.pins, (p+1, p-17))
        west = nand.borrow.fit(tuple(nand.field(1))+nand.pulses("303")+nand.HOLD+
                               nand.PERIOD*3+nand.capture(()))
        self.assertEqual(base.row("01").data, west+"00")
        row = base.row("00")
        for bit, i in (("10", p+1), ("01", p-17)):
            self.assertEqual([row.start+j for j, (u, v) in enumerate(
                zip(row.data, base.row(bit).data, strict=True)) if u != v], [i])

    def test_all_reads(self):
        for bits in ("00", "10", "01", "11"):
            g, u = map(int, bits)
            for flip in (None, 0, 4, 7):
                z = nand.replay(bits, wait=8, alarm=False, flip=flip)
                self.assertEqual(z.operands, tuple(
                    f"{g}{u ^ (flip is not None and flip < i)}" for i in range(8)))
                v = u ^ (flip is not None)
                self.assertEqual(z.stages[0].profile, f"{1-g}{g ^ v}")
                self.assertEqual(z.stages[0].computed, f"0{g & v}")
                self.assertEqual(z.output, 1-(g & v))

    def test_transfers(self):
        stages = (nand.Stage(14), nand.Stage(6, (Sub("000"),)), nand.Stage(10, (Op(6, 1),)))
        for bits in ("11", "10"):
            for flip in (None, 0, 1, 2):
                z = nand.replay(bits, stages=stages, word="0000", r=4, program="AS",
                                alarm=False, flip=flip)
                b = int(bits == "10")
                for i, (step, rec) in enumerate(zip(stages, z.stages, strict=True)):
                    if i == 2:
                        b ^= 1
                    self.assertEqual(rec.incoming, b)
                    g, u = (step.command >> b) & 1, (step.command >> (2+b)) & 1
                    self.assertEqual(rec.profile, f"{1-g}{g ^ u}")
                    b = 1-(g & (u ^ (i == flip)))
                    self.assertEqual(rec.computed, f"0{1-b}")
                    self.assertEqual(rec.result, f"0{b}")
                self.assertEqual(z.output, b)

    def test_branch(self):
        for bits in ("0", "1"):
            for word in ("000", "010"):
                z = nand.replay(bits, stages=(nand.Stage(14),), word=word, alarm=False)
                self.assertEqual(z.stages[0].incoming, int(bits == "1" or "1" in word))
                self.assertEqual(z.output, int(bits == "0" and "1" not in word))

    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_DOCK"), "requires RULE30_SHIFT_DOCK")
    def test_stationary(self):
        for bits in ("00", "10", "01", "11"):
            for flip in (None, 1):
                z = nand.replay(bits, wait=2, flip=flip)
                self.assertEqual(z.alarm, z.expected if z.output else None)
                self.assertEqual(z.output, 1-(int(bits[0]) & (int(bits[1]) ^ (flip is not None))))
        for bits in ("11", "10"):
            for flip in (None, 0):
                z = nand.replay(bits, stages=(nand.Stage(14), nand.Stage(10)),
                                program="AS", flip=flip)
                self.assertEqual(z.alarm, z.expected if z.output else None)
                self.assertEqual(z.output, int(bits == "10" and flip is None))


if __name__ == "__main__":
    unittest.main()
