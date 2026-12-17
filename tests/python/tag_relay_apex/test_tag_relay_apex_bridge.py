import os
import random
import unittest

from research.tag_relay_apex.bridge import tag_relay_apex_bridge as b


class BridgeTests(unittest.TestCase):
    def test_generators(self):
        odd = (13, 8, 1, 3, 10, 9, 12, 15, 4, 11, 2, 0, 6, 14, 5, 7)
        even = (0, 1, 6, 10, 13, 2, 15, 9, 7, 14, 11, 8, 4, 12, 5, 3)
        drop = (5, 3, 13, 7, 11, 2, 6, 3, 1, 4, 10, 14, 12, 8, 0, 15)
        for name, table in (("odd", odd), ("even", even), ("drop", drop)):
            script = b.SHORT[name]
            self.assertEqual(b.geometry(script), (2089, 26612))
            self.assertEqual(tuple(b.station(script, j) for j in range(16)), table)

    def test_all_ranks(self):
        rng = random.Random(845)
        for rank in range(1, 17):
            image = rng.sample(range(16), rank)
            table = image + rng.choices(image, k=16-rank)
            rng.shuffle(table)
            code = b.compile(table)
            self.assertEqual(b.geometry(code), (43639, 541678))
            self.assertEqual([b.station(code, i) for i in range(16)], table)

    def test_raw_key(self):
        for name, scripts in b.SHORT.items():
            phases = range(16) if os.environ.get("APEX_BRIDGE_FULL") else (1, 7)
            t = 18014 if name == "plain" else 20103 if name in ("key", "merge") else 26612
            for i in phases:
                _, date, out = b.replay(scripts, i, "101100"*6, left="1100", right="01101")
                self.assertEqual((date, out), (t, b.station(scripts, i)))

    @unittest.skipUnless(os.environ.get("APEX_BRIDGE_FULL"), "large stationary return")
    def test_full_table(self):
        table = tuple((j*j+3*j+7) % 16 for j in range(16))
        _, ticks, out = b.replay(b.compile(table), 9, "001101"*8, left="01", right="01001")
        self.assertEqual((ticks, out), (b.FULL_COST, table[9]))


if __name__ == "__main__":
    unittest.main()
