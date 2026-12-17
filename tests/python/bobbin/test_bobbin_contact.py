"""A stationary detector controlled by the same raw bit through two scheduled reads."""

import unittest

from research.bobbin.contact.bobbin_contact import (
    ALARM, ARRIVAL, HALF, PERIOD, READ, WIDTH, WRITE, initial, replay,
)
from research.bobbin.pin.bobbin_pin import HEADER, launch


class Contact(unittest.TestCase):
    def test_five_slots(self):
        for a in (0, 1):
            for b in (0, 1):
                x = initial(a, b)
                self.assertEqual(x >> 39, HEADER)
                self.assertEqual([x >> i & 1 for i in range(3, 8)], [b, b, b, 1 - a, 1 - b])
                self.assertEqual(x & ~248, initial(1, 1) & ~248)

    def test_real_windows(self):
        for a in (0, 1):
            for b in (0, 1):
                q = replay(a, b)
                self.assertEqual((q.launch, q.returned), (1 - (a & b),) * 2)
                self.assertEqual(len(q.windows), WIDTH)
                self.assertNotIn(ALARM, q.windows[:-1])
                self.assertEqual(q.windows[-1], 6 + (a & b))
                self.assertEqual(q.first, None if a & b else ARRIVAL)
                self.assertEqual(q.launch ^ a, (1 - a) | b)

    def test_source_dates(self):
        start, a = launch(1, 1, 11)
        end, b = launch(1, 1, 14)
        self.assertEqual((start, a.bits), (WRITE, "00010000"))
        self.assertEqual((end, b.bits), (READ, "10000"))
        self.assertEqual((11 + 1 + 3, 14 + 1), (15, 15))
        self.assertEqual((WRITE - ARRIVAL, READ - ARRIVAL), (-34_347_541, -23_337_493))
        for x, y, stop in ((0, 0, 3), (0, 1, 14), (1, 0, 9)):
            t, q = launch(x, y, stop)
            self.assertEqual(q.bits, "")
            self.assertLess(t, WRITE)

    def test_arbitrary_delay(self):
        self.assertEqual(PERIOD, 2 * HALF)
        for n in (0, 1, 10**8):
            arrival = ARRIVAL + n * PERIOD
            self.assertLess(READ + n * PERIOD, arrival)
            self.assertEqual((arrival - READ) % PERIOD, (ARRIVAL - READ) % PERIOD)


if __name__ == "__main__":
    unittest.main()
