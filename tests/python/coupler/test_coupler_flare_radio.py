import unittest

from research.coupler.flare_mark.coupler_flare_mark import board
from research.coupler.flare_radio.coupler_flare_radio import (DECODE, FIELDS, Reading, column, receive, replay,
                                 transmitter)


class FlareRadioTests(unittest.TestCase):
    def test_literal_data(self):
        x = transmitter("0110")
        self.assertEqual((len(x.data), len(x.left), x.right), (197, 143, "0"))
        sites = [198, 197, 195, 192]
        self.assertEqual([x.start+i for i in FIELDS], sites)
        for data in DECODE.values():
            y = transmitter(data)
            self.assertEqual("".join(str(y[i]) for i in sites), data)
            self.assertTrue(all(y[i] == x[i] for i in range(-170, 220) if i not in sites))

    def test_direct_and_diagnostic(self):
        seen = {replay(i) for i in range(16)}
        self.assertEqual(len(seen), 16)
        self.assertEqual([r.data for r in seen if r.accepted], ["0110"])
        self.assertEqual({r.data for r in seen}, {f"{i:04b}" for i in range(16)})

    def test_first_pair_only(self):
        x = column(transmitter("0110"))
        y = column(transmitter("1110"))
        self.assertEqual(receive(x+y), Reading(True, "0110"))
        self.assertEqual(receive(y+x), Reading(False, "1110"))
        self.assertEqual(receive("1"*257+"".join(y)), Reading(False, "1110"))
        self.assertIsNone(receive(x[:1100]))

    def test_no_message(self):
        self.assertIsNone(receive(column(board(0))))
        self.assertIsNone(receive("10"*5000))

    def test_invalid(self):
        for data in ("", "011", "01100", "011x"):
            with self.assertRaises(ValueError):
                transmitter(data)


if __name__ == "__main__":
    unittest.main()
