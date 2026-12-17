from itertools import product
from unittest import TestCase

from research.copper.anthem.copper_anthem import heartbeat
from research.copper.verse.copper_verse import appointment, compiled, rank
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.track.beacon.track_beacon import distance, walk


class TestVerse(TestCase):
    def test_compiled(self):
        for a, b in ((0, 1), (1, 3), (4, 9), (17, 34), (32, 96)):
            x, y = compiled(a, b), compiled(a, b, True)
            self.assertEqual(x[:-1], y[:-1])
            self.assertEqual((x.head, y.head), (1, 0))
            self.assertEqual(x.command % 8, 5)
            self.assertGreater(x.command, x.bits*8+3)
        self.assertEqual(compiled(0, 1).bits, 914846687232)

    def test_command(self):
        for depth, n, payload in product(range(4), (3, 5, 9, 15), ("0", "1011")):
            program = latch(payload).program
            w = ("101001110" * (1+n*(1 << depth)//9))[:n << depth]
            for i, bit in enumerate(w[2 << depth::4 << depth]):
                k = rank(depth, n, i)
                states = list(program.states(encode(w), k+1))
                phase, tape = states[k]
                self.assertEqual((phase, tape[0]), (5, bit))
                append = program.rules[5] if bit == '1' else ''
                self.assertEqual(states[k+1], (6, tape[1:]+append))

    def test_calibration(self):
        # Moving Rule 30 from the independent two-bit test seed.
        for k in range(3, 10):
            j = distance(k+1)
            x, series = 3, []
            for _ in range(4 << k):
                series.append(x >> j & 1)
                x = walk(x, 1)

            def f(i):
                return series[i % len(series)]

            for d in range(1, (2 << k)+1):
                ages = (11, 11+d) if d % 3 else (11+d, 11)
                start = (1 << (3*k+9))+d
                t = appointment(f, k, ages, start)
                self.assertGreaterEqual(t, start)
                self.assertEqual(tuple(f(a+t) for a in ages), (0, 1))

    def test_short_physical_plate(self):
        for bit, tail in product((0, 1), ("00", "1100101")):
            self.assertEqual(heartbeat(3, bit, tail)[1:],
                             (460, 461) if bit else (None, None))
