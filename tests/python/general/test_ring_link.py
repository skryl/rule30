"""Compare gate words to their independent truth tables and raw forward ticks."""

import itertools
import unittest

from research.general.ring_scan import ring_link as link


def reference(program, flips):
    operands, sums, answers = "", "", ""
    v = 0
    for j, s in enumerate(program):
        m = (s.a & s.b) ^ s.c
        operands += str(m)
        r = m ^ (j in flips)
        sums += str(r ^ v)
        v = (link.GATES.index(s.op) >> (r + v)) & 1
        answers += str(v)
    return operands, sums, answers


class Link(unittest.TestCase):
    def test_every_pair_and_edit(self):
        slots = [link.Slot(*args) for args in itertools.product(range(2), range(2),
                                                               range(2), link.GATES)]
        for pair in itertools.product(slots, repeat=2):
            for edits in ((), (0,), (1,), (0, 1)):
                self.assertEqual(link.execute(pair, edits), reference(pair, edits))

    def test_long_chain(self):
        code = tuple(link.Slot(j & 1, (j//5) & 1, (j//9) & 1, link.GATES[(j//11) % 8])
                     for j in range(1000))
        edits = range(2, 1000, 3)
        self.assertEqual(link.execute(code, edits), reference(code, edits))
        with self.assertRaises(ValueError):
            link.execute(code, (-1,))
        self.assertEqual(link.execute(code, (10, 10)), link.execute(code))

    @unittest.skipUnless(link.EXE.is_file(), "build orbit_fast")
    def test_equal_dates(self):
        self.assertEqual(link.forward(False)[1], ("01", "01", "00"))
        self.assertEqual(link.forward(True)[1], ("01", "10", "11"))


if __name__ == "__main__":
    unittest.main()
