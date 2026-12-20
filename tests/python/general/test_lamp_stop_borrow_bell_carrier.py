from itertools import product
from unittest import TestCase, main

from research.general.lamp_stop import borrow_bell_carrier as lib
from research.general.orbits.orbits import EXE


class Carrier(TestCase):
    def test_period(self):
        self.assertEqual(lib.column("10", "10"), (268340283, 268369723))
        self.assertEqual(lib.column("00", "00"), (268018504, 268419022))
        active = lib.install([], active=True)
        quiet = lib.install([], active=False)
        self.assertEqual(len(active.left), 363832)
        for i in (-5028, -5029, -13100, -500000):
            self.assertEqual(active[i], active[i-lib.PERIOD])
            self.assertEqual(quiet[i], active[i-103958])

    def test_mixed(self):
        prefix = ("10", "11", "01", "00", "11", "10")
        visits = 1200 if EXE.is_file() else 10
        for active in (False, True):
            _, _, observed, times = lib.replay(prefix, visits, active=active)
            pairs = prefix + (("10" if active else "00"),)*visits
            self.assertEqual(observed, pairs)
            self.assertEqual(times, tuple(28*i+2 for i, pair in enumerate(pairs)
                                          if pair == "10"))

    def test_tail(self):
        for pair, active in product(("00", "01", "10", "11"), range(2)):
            head = lib.install([pair], active=active)
            other = lib.install(["10", "00", pair], active=active)
            base = min(head.start, other.start)
            self.assertTrue(all(head[base-i] == other[base-i] for i in range(1, 160)))


if __name__ == "__main__":
    main()
