import unittest

from research.queue_veto.fuse_grid.queue_veto_fuse_grid import replay


class GridTests(unittest.TestCase):
    def test_pair(self):
        for m in range(5):
            step = 1 << m
            for b in (0, 1):
                for filler in ("0", "1"):
                    chars = [filler]*(5*step)
                    chars[::step] = "00"+str(b)+"00"
                    self.assertEqual(replay("".join(chars)),
                                     (("1", 54), ("0", 42), False) if b else
                                     (("1", 10), ("1", 10), True))
