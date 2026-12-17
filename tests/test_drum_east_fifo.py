import itertools
import unittest

from research.drum.east_fifo.drum_east_fifo import HANDOFFS, PHASES, PULSES, install, replay


class DrumEastFifoTests(unittest.TestCase):
    def test_two_literal_sites(self):
        base = install(0, 0)
        self.assertEqual(base.start+len(base.data), 638)
        for a, b in itertools.product(range(2), repeat=2):
            row = install(a, b)
            self.assertEqual(row.start, base.start)
            self.assertEqual((row[209], row[219]), (a, b))
            self.assertFalse(any(row[k] != base[k] for k in range(row.start, 638)
                                 if k not in (209, 219)))

    def test_all_four_orders(self):
        for m, a, b in itertools.product(range(2), repeat=3):
            _, first, source, second, (plain, flipped) = replay(a, b, m)
            self.assertEqual(first, (2730+780*m, -1261-360*m, a))
            self.assertEqual(source, (4212+780*m, -1832-360*m))
            self.assertEqual(second, (4485+780*m, -2071-360*m, b))
            self.assertEqual(plain, ((1, b),)*2)
            self.assertEqual(flipped, ((1, 1-b),)*2)

    def test_hidden_storage(self):
        self.assertEqual(len(set(PHASES)), 4)
        self.assertEqual(len({x % (1 << 221) for x in PHASES}), 1)
        for i in (0, 2):
            self.assertFalse((HANDOFFS[i] ^ HANDOFFS[i+1]) % (1 << 553))
        self.assertEqual((PULSES[0] ^ PULSES[1]) % (1 << 125), 1 << 124)

    def test_tails_and_backend(self):
        args = (1, 0, 0, ((1, 1), (0, 0)))
        self.assertEqual(replay(*args)[1:], replay(*args, "python", "10", "1101")[1:])

    def test_invalid_inputs(self):
        for a, b, delay in ((0, 1, -1), (1, 2, 0), (2, 0, 1)):
            with self.assertRaises(ValueError):
                install(a, b, delay)
