"""The real eastern bit, one-site comparison and a stationary B75 alarm."""
import unittest

from research.penta_toll_east.strike_port.penta_toll_east_strike_port import CONTACT, PICKUP, replay, seed


class StrikePortTest(unittest.TestCase):
    def test_initial_difference(self):
        a, b = seed("0"), seed("1")
        self.assertEqual(a.start, b.start)
        self.assertEqual([a.start+i for i, pair in enumerate(zip(a.data, b.data))
                          if pair[0] != pair[1]], [13])

    def test_unedited_alarm(self):
        off = replay("0", scan=True)
        on = replay("1", scan=True)
        self.assertEqual((off.pickup, off.at_pin, off.alarm, off.vertical), (0, 0, False, ()))
        self.assertEqual((on.pickup, on.at_pin, on.alarm, on.vertical), (1, 1, True, (70515,)))

    def test_physical_diagnostics(self):
        for data in ("0", "1"):
            r = replay(data, flip=PICKUP)
            self.assertEqual(r.at_pin, 1-int(data))
            self.assertEqual(r.alarm, data == "0")
        self.assertFalse(replay("1", flip=CONTACT).alarm)
        self.assertFalse(replay("0", flip=CONTACT).alarm)

    def test_other_payloads(self):
        for data in ("", "10", "100001"):
            r = replay(data)
            self.assertEqual(r.pickup, r.at_pin)
            self.assertEqual(r.alarm, bool(r.at_pin))


if __name__ == "__main__":
    unittest.main()
