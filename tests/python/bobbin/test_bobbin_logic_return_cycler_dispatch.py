import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_dispatch import (
    AFTER, BEFORE, CLEAR, PACKETS, REST, SIGNALS, Dispatch, replay,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_relay import (
    READ, block, data,
)


class TestCyclerDispatch(unittest.TestCase):
    def test_driver_and_insert(self):
        for branch, s in enumerate(SIGNALS):
            for n in (2*branch, 2*branch+25):
                _, exposed = block(READ, data(1, n))
                self.assertEqual(block('4'+s+CLEAR[branch], exposed), (s+REST[branch], ''))
            for aperture in (0, 1, 29):
                self.assertEqual(block(s, BEFORE+'0'*aperture+AFTER), (s, '0'*aperture))

    def test_every_packet(self):
        for branch, s in enumerate(SIGNALS):
            for i, p in enumerate(PACKETS):
                y = str(i % 5) if i//5 == branch else ''
                self.assertEqual(block(s, p), (s, y))

    def test_literal_width(self):
        c = Dispatch()
        for first, second in ((3, 2), (8, 2), (3, 7), (23, 37)):
            raw, node = c.build(2, first, 3, second)
            self.assertEqual(raw.length[node], 352973590+5*(first+second))

    def test_both_outcomes(self):
        self.assertEqual(replay(2, 3, 3, 2),
                         (352973615, 13575402145, 13578627688, '0'))
        self.assertEqual(replay(2, 5, 3, 2),
                         (352973625, 13579266900, 13582531341, '1'))
        self.assertEqual(replay(5, 5, 3, 2),
                         (629538070, 53756635930, 53759861473, '0'))

    def test_reserved_residues(self):
        for n in (1, 3, 4):
            with self.assertRaises(ValueError):
                replay(0, n, 3, 2)


if __name__ == '__main__':
    unittest.main()
