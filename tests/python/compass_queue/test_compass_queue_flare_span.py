import unittest

from research.compass_queue.flare_span import compass_queue_flare_span as span
from research.general.orbits.orbits import sample


class Span(unittest.TestCase):
    def test_clock(self):
        self.assertEqual(span.launches(False), ((0, "01"), (6, "1"), (22, "")))
        self.assertEqual(span.launches(True), ((0, "11"), (770, "11"), (786, "1")))
        for b, delta in ((0, 14), (1, 16)):
            z = span.fuel(b)
            self.assertEqual(z >> delta & 1, 1)
            self.assertEqual((span.evolve(z, 32) ^ z).bit_length()-1, delta)

    def test_initial_pair(self):
        for n in (0, 2, 11, 10**6):
            x, y = (span.encode(n, b) for b in (0, 1))
            self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
            self.assertEqual((x.start, len(x.data)), (9+13*n, 28))
            self.assertEqual([i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b], [21])

    def test_arrival(self):
        for n in (0, 2, 19):
            self.assertIsNone(span.replay(n, 0).first)
            self.assertEqual(span.replay(n, 1).first, 7597+26*n)
            self.assertEqual(span.replay(n, 1, edit=True).first, 9709+26*n)

    def test_gate(self):
        x = span.encode(0, 1)
        windows = [(11*i, x.start, 4) for i in range(690)]
        _, cells = sample(x, windows, "python")
        self.assertEqual(cells[:-1], ["0001"]*689)
        self.assertEqual(cells[-1], "0000")
        self.assertEqual(span.replay(1, True, edit=True, backend="python").first, 9735)

    def test_common_receiver(self):
        self.assertEqual(span.packet(False), 429)
        self.assertEqual(span.packet(True), 49)
        self.assertEqual(span.packet(True, edit=True), 429)
        self.assertEqual(span.SHIFT, 265122)
        self.assertEqual(span.DEADLINE, 537877)

    def test_bad_parameters(self):
        with self.assertRaises(ValueError):
            span.encode(-1, True)
        with self.assertRaises(ValueError):
            span.encode(0, -1)
        with self.assertRaises(ValueError):
            span.packet(False, edit=True)
        with self.assertRaises(ValueError):
            span.strip(15)
