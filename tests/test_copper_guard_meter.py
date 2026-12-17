from itertools import product
from unittest import TestCase, skipUnless

from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import launch
from research.copper_guard.overview.copper_guard import encode, target
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row, words


def high(a, b):
    return any((b >> j)-(a >> j) == 155 for j in range(b.bit_length()))


class TestCopperGuardMeter(TestCase):
    def test_delete(self):
        for prefix in words(8):
            for tail in ("", "101", "1100011"):
                self.assertFalse(high(launch(0, prefix+tail), launch(3*len(prefix), tail)))

    def test_first_mark(self):
        for rules in product(("", "1", "00", "10", "011"), repeat=2):
            for mark in range(2):
                source = Target(Program(rules), mark)
                compiled = target(source)
                for w in words(3):
                    raw = source.program.states(w, 10)
                    first = next((4*i+4 for i, (k, u) in enumerate(raw)
                                  if k == mark and u.startswith("1")), None)
                    a = launch(0, encode(w))
                    checkpoints = compiled.program.states(encode(w), 44)
                    measured = next((i for i, (_, u) in enumerate(checkpoints)
                                     if high(a, launch(3*i, u))), None)
                    self.assertEqual(measured, first)

    @skipUnless(EXE.is_file(), "requires orbit_fast")
    def test_unqualified_interval(self):
        # The unmarked 0010 packet visits 2469, 2472, 2496, 2560, 4096.
        a = 2469
        windows = [(32*n+1, 32*n+1-84, 83) for n in range(a+1, 4097)]
        _, bands = sample(Row("11"), windows)
        meters = [0]*82
        first = None
        for age, row in enumerate(bands, a+1):
            self.assertEqual(row[-1], "1")
            depth = 82-row[:-1].rfind("1")
            self.assertLessEqual(depth, 82)
            for i in range(depth):
                meters[i] = min(meters[i]+1, 156)
            reading = 155 in meters
            self.assertEqual(reading, high(a, age))
            if reading and first is None:
                first = age
            if age in (2472, 2496, 2560, 4096):
                self.assertFalse(reading)
        self.assertEqual(first, a+155)
