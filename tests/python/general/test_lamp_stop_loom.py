"""Raw streamed tag output, input locality and alarm reversal."""
import unittest

from research.general.lamp_stop import loom
from research.general.rule30.rule30 import words


class LampStopLoom(unittest.TestCase):
    def test_disjoint_letter_blocks(self):
        for count in (1, 2, 3):
            zero = loom.program("0", count)
            one = loom.program("1", count)
            self.assertEqual(len(zero), len(one))
            self.assertNotEqual(zero, one)
            self.assertEqual(loom.program("010", count), zero+one+zero)
            for last in (False, True):
                for p in (0, 1):
                    for b in (0, 1):
                        code = (zero, one)[b][-8:] if last else loom.program(str(b), 2)[:8]
                        s = p
                        marks = []
                        for i, c in enumerate(code, 1):
                            s = loom.TRIT.act(loom.COMMANDS[int(c)], s)
                            if i in (1, 2, 3, 4, 5, 7):
                                marks.append(s == 2)
                        self.assertEqual(marks, [p and b]*4+[not p and b, last and not p and not b])
                        self.assertEqual(s, p ^ (last and not b))

    def test_all_three_bit_inputs(self):
        for word in words(3):
            r = loom.replay(word, periods=2)
            self.assertEqual(r.phase, 4 if word.count("0") % 2 == 0 else 0)
            self.assertEqual(bool(r.hits), bool(r.phase))
            self.assertEqual(bool(r.changed), not r.phase)

    def test_mixed_inputs(self):
        a = loom.replay("01011")
        b = loom.replay("01111")
        self.assertEqual((a.packets, b.packets), (80, 80))
        self.assertEqual((len(a.tape), len(b.tape)), (152, 64))
        self.assertEqual(a.hits, (17301, 17318, 17335))
        self.assertEqual(a.hits, b.changed)
        self.assertEqual((a.changed, b.hits), ((), ()))
        self.assertEqual((a.gate, b.gate), ("000", "001"))

    def test_sixth_epoch(self):
        r = loom.replay("001", depth=1)
        self.assertEqual(r.packets, 192)
        self.assertEqual(len(r.tape), 264)
        self.assertEqual(r.hits, (41493, 41510, 41527))


if __name__ == "__main__":
    unittest.main()
