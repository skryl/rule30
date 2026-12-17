from itertools import product
from unittest import TestCase

from research.copper.chant.copper_chant import age, command, relay, source, strobe, tape


class TestChant(TestCase):
    def test_commands(self):
        for payload, n, b in product(("", "010", "11110", "101"*32), range(6), range(2)):
            k = command(n)
            events, states = source(payload, n, b)
            end = k+201
            self.assertEqual(events, tuple(range(20, end, 40)) if b else ())
            if b:
                self.assertEqual(states[k], (2, "1"+"0"*9))
                self.assertEqual(states[k+10][1], tape(n, 1))
            else:
                self.assertEqual(states[k], states[k+48])

    def test_timing(self):
        for n in (0, 1, 9, 30):
            k = command(n)
            _, live = source("010", n, 1)
            _, silent = source("010", n, 0)
            d = age(0, silent[0][1])-age(0, live[0][1])
            self.assertEqual(d, 1 << (k+1))
            delay = strobe(n)
            self.assertEqual(delay, age(k, live[k][1])-517)
            self.assertLess(delay, age(1, silent[1][1])-age(0, silent[0][1]))
            for p in (1, 2**51):
                due = 259*p*delay + 331
                self.assertLess(p*(age(k+10, live[k+10][1])-517), due)
                self.assertLess(due, p*(age(k+11, live[k+11][1])-517))

    def test_high(self):
        for links, b, tail in product((0, 1, 5, 17), range(2), ("0", "1", "00111")):
            self.assertEqual(relay(links, b, tail)[1], 73+129*links if b else None)
