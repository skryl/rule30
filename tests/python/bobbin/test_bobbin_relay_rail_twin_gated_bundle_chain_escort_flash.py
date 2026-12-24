"""Geometry and parser checks for the moving command reader."""

from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_flash import (
    GATE, address, check, decode, reader, width, word,
)


class TestEscortFlash(TestCase):
    def test_rates(self):
        self.assertLess(width(4314), 2**53)
        self.assertEqual(54*4314*3*181116, 126576176688)
        self.assertEqual(len(word(width(4314)-2)), 54)

    def test_roundtrip(self):
        rng = Random(1997)
        for d in (1, 2, 24, 4314):
            for _ in range(100):
                r = rng.randrange(d)
                a = rng.randrange(2*d, 63*d)
                b = rng.randrange(a+1, 64*d)
                payload = word(address(d, r, a, b))
                code = sum(bit << k for k, bit in enumerate(payload[1:]))
                self.assertEqual(decode(d, code), (r, a, b))

    def test_start(self):
        for d in (1, 2, 24, 4314):
            for i in (1, d, d+1):
                (p, code, q), = check(d, i, [None])
                self.assertGreater(p.time, GATE.time)
                self.assertEqual(code, 0)
                self.assertIsNone(q)

    def test_multi(self):
        for d in range(1, 6):
            for i in range(1, 11):
                commands = [(2*d, 2*d+1), (2*d+2, 3*d+3), None]
                results = check(d, i, commands)
                self.assertEqual(len(results), 3)
                self.assertEqual(results[-1][1], 0)

    def test_example(self):
        first = check(24, 264, [(84, 121), (168, 375), None])
        second = check(24, 576, [(84, 121), (84, 122)])
        self.assertEqual(first[0][1], second[0][1])
        self.assertEqual(first[1][1], 207420690)
        self.assertEqual(second[1][1], 67491390)
        self.assertEqual(word(first[1][1])[:4], [0, 0, 1, 0])
        self.assertEqual(word(second[1][1])[:4], [0, 0, 1, 1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            next(reader(2, lambda _: "00"))
        with self.assertRaises(ValueError):
            next(reader(2, lambda _: "01"))
        with self.assertRaises(ValueError):
            word(2**53)


if __name__ == "__main__":
    main()
