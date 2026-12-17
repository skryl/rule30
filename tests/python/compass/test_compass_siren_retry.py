from math import gcd
from unittest import TestCase

from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import launch
from research.compass.siren.compass_siren import FLAG, encode, trace
from research.compass.siren_retry.compass_siren_retry import EXAMPLE, SWEEP, Sender, block, example
from research.general.rule30.rule30 import Program


class TestRetry(TestCase):
    def test_independent_queue(self):
        sender = Sender.setup(EXAMPLE, "1")
        n = 34
        times = list(block(sender, 4*n, n, skip=5, count=n-5))
        queue = list(trace(EXAMPLE, "1", 4*(2*n)))
        self.assertEqual(sender.scale, 2**48)
        for i, t in enumerate(times, 5):
            m = 4*(n+i)
            e = queue[m]
            self.assertEqual(e.tape, FLAG*(n+i))
            self.assertEqual(queue[m+1].appendant, FLAG)
            age = launch(3*m, e.tape)
            period = 2**(3*m+4)
            first = (age//period+1)*period
            self.assertEqual(first//period % 2, 0)
            self.assertEqual(t, sender.scale*first - sender.initial)

    def test_unrelated_data_behind_flags(self):
        sender = Sender.setup(Target(Program(("", "10", "010")), 1), "011")
        rest = encode("011") + FLAG + encode("110")
        for k, t in enumerate(block(sender, 80, 20, rest, 8, 12), 8):
            tape = FLAG*(20-k) + rest + FLAG*(2*k)
            j = 3*(80+4*k)
            expect = (launch(j, tape) + (11 << j))*sender.scale - sender.initial
            self.assertEqual(t, expect)

    def test_full_sweep_and_lock(self):
        for skip in (0, 1, 300, 456):
            _, times = example(skip)
            self.assertEqual({t % SWEEP for t in times}, set(range(SWEEP)))
            strides = {(b-a) % SWEEP for a, b in zip(times, times[1:])}
            self.assertEqual(len(strides), 1)
            self.assertEqual(gcd(strides.pop(), SWEEP), 1)
            self.assertEqual({t % 11 for t in times}, {3, 4, 8, 10})

    def test_unauthenticated(self):
        s = Sender.setup(EXAMPLE, "0")
        self.assertFalse(any(x.burst for x in trace(EXAMPLE, "0", 100)))
        with self.assertRaises(ValueError):
            list(block(s, 0, 100, skip=1, count=100))
        with self.assertRaises(ValueError):
            list(block(s, 2, 500))
        with self.assertRaises(ValueError):
            s.read(4, 0)
