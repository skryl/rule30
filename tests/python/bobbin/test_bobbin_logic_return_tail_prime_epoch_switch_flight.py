"""One pin, a distant arriving bit, and a constant-spacing strip of writes."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_flight as flight
from research.general.orbits.orbits import EXE


LOAD = 19 | ((0x9D17 << 7) & ~(1 << 13))


class FlightTest(TestCase):
    def check_strip(self, landing, pairs, suffix):
        _, runs = landing.replay(pairs, suffix)
        a, b = runs
        r, t = landing.ray, landing.tick
        self.assertEqual(a[0] ^ b[0], 1 << landing.pin)
        for u in range(t):
            self.assertLess(a[u] ^ b[u], 1 << landing.bound)
        self.assertEqual((a[t] ^ b[t]).bit_length(), r+1)
        path = flight.history(runs, landing.pin, r, t)
        self.assertEqual(path[0], (landing.pin, 0))
        self.assertEqual(path[-1], (r, t))
        self.assertGreaterEqual(2*(len(path)-1), r-landing.pin)
        for run in runs:
            c = run[t] >> r & 1
            for i, (x, y) in enumerate(pairs):
                old = run[t+i] >> (r+2*i)
                self.assertEqual(old & 7, c + 2*x + 4*(y ^ x))
                c = y ^ (c and not x)
                self.assertEqual(run[t+i+1] >> (r+2*i+2) & 1, c)
        if all(not x for x, y in pairs):
            last = flight.history(runs, landing.pin, r+2*len(pairs), t+len(pairs))
            self.assertEqual(last, path+[(r+2*i, t+i) for i in range(1, len(pairs)+1)])

    def test_all_two_step_programs(self):
        landing = flight.find(LOAD, 13, 34, 500)
        for x, y, a, b in product(range(2), repeat=4):
            self.check_strip(landing, [(x, y), (a, b)], 0xA93)

    def test_active_chain_and_resets(self):
        bound = 128 if EXE.is_file() else 48
        landing = flight.find(LOAD, 13, bound, 2048)
        first = [(0, i % 3 == 0) for i in range(16)]
        self.check_strip(landing, first, 0)
        self.check_strip(landing, first+[(1, 1), (0, 1), (1, 0)], 0x9019)
        self.assertEqual(landing.encode(first),
                         landing.encode(first+[(1, 1)]) % (1 << (landing.ray+33)))
