import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.curtain_stream.hidden_tile_curtain_stream import replay


class CurtainStreamTest(unittest.TestCase):
    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_decoy(self):
        _, result = replay(["0101"])
        self.assertEqual(result.horizon, 84665)
        self.assertEqual(result.narrow_through_first, (77888,))
        self.assertIsNone(result.first)

    def test_invalid(self):
        for inputs in (["010"], ["00000"], ["010x"]):
            with self.assertRaises(ValueError):
                replay(inputs)
