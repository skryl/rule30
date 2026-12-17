import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from research.flare.first.flare_first import bit
from research.flare.tidepool.flare_tidepool import WEST
from research.penta.equal.penta_equal import INPUTS, payload
from research.penta.equal_late.penta_equal_late import START, check_setup, geometry, prepare
from research.penta.match_tide.penta_match_tide import compile_helper
from research.general.rule30.rule30 import Row


class Late(unittest.TestCase):
    def setUp(self):
        start = START-len(WEST)
        self.west = Row(WEST, start, "".join(str(bit(37+start-i)) for i in range(143)))

    def test_geometry(self):
        with self.assertRaises(ValueError):
            geometry(-1)
        self.assertEqual(geometry(1), (16384, 524329, 507945))
        for n in range(144):
            d, spread, offset = geometry(n)
            self.assertEqual((spread+39*d) % 143, 0)
            self.assertGreaterEqual(offset, 31*d)
            self.assertEqual(offset+d, spread)

    def test_zero_delay(self):
        for raw in INPUTS:
            x = prepare(self.west, raw, 0, None)
            self.assertEqual(x.data, WEST+payload(raw))

    def test_preimage_with_short_terminal_word(self):
        # Keeping only eight terminal cells makes this check quick.
        # The command ray lies entirely east of the abbreviated prefix.
        with TemporaryDirectory() as tmp:
            helper = Path(tmp)/"columns"
            compile_helper(helper)
            previous = set()
            for raw in INPUTS:
                x = prepare(self.west, raw, 1, helper)
                _, contact = check_setup(self.west, x, raw, 1, "auto")
                self.assertEqual(contact is None, raw == "00")
                self.assertEqual(x.data[-38:], payload(raw))
                previous.add(x.data[-54:-38])
            self.assertGreater(len(previous), 1)


if __name__ == "__main__":
    unittest.main()
