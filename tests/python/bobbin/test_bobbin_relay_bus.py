"""Literal operands, generated requests, and periodic replays in raw Rule 30."""

import unittest
from itertools import product

from research.bobbin.relay.bobbin_relay_bus import (
    check_codes, demo, literal, memory, replay, request,
)


class Bus(unittest.TestCase):
    def test_masks(self):
        check_codes()
        self.assertEqual(literal(0)^literal(1), 1 << 27)
        self.assertEqual(memory(0)^memory(1), 1 << 23)
        for a, b in product(range(2), repeat=2):
            self.assertEqual(request(a, b)^request(1-a, b), 1 << 25)
            self.assertEqual(request(a, b)^request(a, 1-b), 1 << 19)

    def test_raw_periodic(self):
        for c, a, b in product(range(2), repeat=3):
            row = demo(c, a, b)
            self.assertEqual([int(row[i]) for i in (7, 20, 17)], [c, a, b])
            direct = replay(c, a, b)[1]
            edited = replay(c, a, b, flip=True)[1]
            self.assertEqual(direct[:4], direct[4:])
            self.assertEqual(direct[:4], edited[:4])
            self.assertEqual(edited[4:], replay(1-c, a, b)[1][:4])
            self.assertEqual(int(direct[1][-1]), int(not (a and b)))
            self.assertEqual(int(direct[1][3]), c & a & b)


if __name__ == "__main__":
    unittest.main()
