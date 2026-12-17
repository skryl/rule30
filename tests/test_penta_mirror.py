from random import Random
from unittest import TestCase

from research.penta.mirror.penta_mirror import P, color, replay, trace


class Mirror(TestCase):
    def test_raw_noise(self):
        # Every off-phase bit is the complement of its turn's data.
        for D, N, bits in ((2, 1, "10011"), (4, 2, "0011"), (6, 3, "101")):
            hits = replay(D, N, bits)
            self.assertEqual("".join(str(h.bit) for h in hits), bits)
            for k, h in enumerate(hits):
                self.assertEqual(h.source, P*k+8)
                self.assertEqual(h.returned, P*D*(N+k))
                self.assertEqual(h.offset+h.tick, h.returned)
                self.assertEqual(h.tick-h.offset, h.source+k%2)

    def test_continuous(self):
        # Check all read events, including those still in flight.
        end = 800000
        hits = list(trace(2, 1, lambda t: 1, end))
        expected = [k for k in range(end//P+1) if (P*k+8+k%2+2*P*(1+k))//2 <= end]
        self.assertEqual([h.source for h in hits], [P*k+8 for k in expected])

    def test_tails(self):
        r = Random(30)
        for _ in range(1000):
            i = r.randrange(24*P, 1000*P)
            self.assertEqual(color(4, 6, i), color(4, 2, i))
            self.assertEqual(color(4, 6, i), color(4, 6, i+8*P))

    def test_validation(self):
        for args in ((1, 1, "0"), (3, 1, "0"), (2, 0, "1"), (2, 1, "b")):
            with self.assertRaises(ValueError):
                replay(*args)
