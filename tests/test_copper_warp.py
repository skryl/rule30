from itertools import product
from unittest import TestCase

from research.copper.warp.copper_warp import replay


class TestWarp(TestCase):
    def test_table_and_edit(self):
        for x, hit, miss, edit in product(range(2), repeat=4):
            _, data = replay(x, hit, miss, edit=edit)
            out = (miss if x else hit) ^ edit
            self.assertEqual(data, [str(1-x), str(out ^ edit), str(out)])
