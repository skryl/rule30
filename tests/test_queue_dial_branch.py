import itertools
import unittest

from research.queue_dial.branch.queue_dial_branch import CARE, GUARD, MASKS, PINS, alarm, pins, relay, target
from research.queue_dial.tri.queue_dial_tri import source
from research.watch_head_canal.needle.watch_head_canal_needle import age


class DialBranchTest(unittest.TestCase):
    def test_source(self):
        for m in MASKS:
            run = source(m)
            j, tick = target(m)
            self.assertEqual(j, 9-int(m[2]))
            delay = tick-112*(age(8, run.generated)-age(0, run.tape))
            self.assertEqual(delay, 86016*(j-8))

    def test_orbit(self):
        words = [z & CARE for m in MASKS for z in relay(m)]
        self.assertCountEqual(words, list(GUARD))
        self.assertEqual(len(words), 16)

    def test_diagnostic(self):
        self.assertEqual(CARE.bit_count(), 71)
        for guard in GUARD:
            for bits in itertools.product(range(2), repeat=4):
                z = guard | sum(b << i for b, i in zip(bits, PINS, strict=True))
                self.assertEqual(pins(z), bits)
                self.assertEqual(z & CARE, guard)
                a, b, c, _ = bits
                self.assertEqual(alarm(z), (a & b) ^ c)
