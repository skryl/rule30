from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three import (
    HEAD, MARKER, PLATE, PULSE, ROTATED, WIDTH, clock, layout, read, search,
)
from research.general.orbits.orbits import sample


class TestTwentyThree(TestCase):
    def test_hidden_cycle(self):
        self.assertEqual(search(), (WIDTH, PLATE[0]))
        for bit, word in enumerate(PLATE):
            self.assertEqual(word >> 7 & 1, bit)
            self.assertEqual(clock(word, PULSE[::-1]), (PLATE[1-bit], ROTATED[::-1]))

    def test_generated_phase(self):
        for n, bit, tail in product((0, 1, 2, 9, 100), (0, 1), ("0", "2")):
            # Exercise the transducer with a specified incoming trace.
            # This check alone does not construct a row to realize that trace.
            incoming = PULSE[::-1]*n + MARKER + tail*160
            _, trits = clock(PLATE[bit], incoming)
            stop = 23*n + 195
            self.assertEqual(trits[:stop], (ROTATED[::-1]*(n+9))[:stop])
            self.assertEqual(trits[stop:stop+2], "20" if n % 2 ^ bit else "12")

    def test_headers_and_strobes(self):
        for n, bit in product((0, 1), repeat=2):
            row = layout(n, bit)
            _, (raw,) = sample(row, [(0, -266, 267)])
            self.assertEqual(int(raw, 2), 1 << 266 | PLATE[bit] << 24 | HEAD[n])
            expected = ["0000"]*n + ["1011" if bit ^ n else "0110"]
            for engine in ("auto", "python"):
                self.assertEqual(read(row, n+1, backend=engine)[1], expected)

    def test_invalid(self):
        for n, bit in ((2, 0), (0, -1)):
            with self.assertRaises(ValueError):
                layout(n, bit)
        with self.assertRaises(ValueError):
            read(layout(0, 0), 0)
