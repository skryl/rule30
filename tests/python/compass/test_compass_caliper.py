from unittest import TestCase, skipUnless

from research.compass.caliper.compass_caliper import compact, observe, stretch, sweep
from research.compass_queue.overview.compass_queue import encode as install
from research.compass.siren.compass_siren import body
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program


class TestCaliper(TestCase):
    def test_all_gaps(self):
        for width in range(1, 26):
            edge = -2-width
            for gap in range(1, width+1):
                row = {-2, -2-gap, edge}
                for old in range(30):
                    new, hit, mark = sweep(row.__contains__, edge-old)
                    self.assertEqual((new, hit), (edge-max(old, gap), old < gap))
                    if 0 < old < gap:
                        self.assertEqual(mark, -2-old)
                        other = sweep((row | {mark}).__contains__, edge-old)
                        self.assertEqual(other[:2], (edge-old, False))

    def test_meeting(self):
        for width in range(1, 21):
            edge = -2-width
            for n in range(21):
                for b in (0, 1, 2, 13):
                    left, hit = stretch(lambda i: i == edge, edge-n, b)
                    self.assertEqual((left, hit), (edge-n*b, width <= n))

    def test_generated_pair(self):
        log, _ = compact("10", ("11", "", "", ""), 4)
        self.assertEqual([e.head for e in log], [1, 0, 1, 1])
        self.assertEqual([e.pair for e in log], [False, False, False, True])
        self.assertEqual(log[0].station, -224258)
        self.assertEqual(log[0].finish-log[0].seen, 32*64*body("11"))
        self.assertEqual((log[-1].seen, log[-1].contact), (260896, -43))

    def test_left_padding(self):
        log, _ = compact("10", ("1", "", ""), 3)
        self.assertEqual([e.head for e in log], [1, 0, 1])
        other, _ = compact("10", ("1", "", ""), 3, pad=180)
        self.assertEqual(log, other)

    def test_zero_and_empty(self):
        log, _ = compact("0", ("1",), 3)
        self.assertEqual([e.head for e in log], [0, None])
        self.assertFalse(any(e.pair or e.station is not None for e in log))

    def test_limits(self):
        with self.assertRaises(ValueError):
            compact("1", ("1",), 1)
        with self.assertRaises(ValueError):
            compact("10", ("1",), 1, depth=4)
        with self.assertRaises(ValueError):
            compact("10", ("1",), 1, pad=-1)

    @skipUnless(EXE.is_file(), "native light cones")
    def test_native(self):
        actual, film = observe(install(Program(("",)), "10"), 1, 1, 3, verify=True)
        self.assertEqual([e.head for e in actual], [1, 0, None])
        self.assertEqual(film.check()[1], 11312)
        log, film = compact("10", ("11", "", "", ""), 4, verify=True)
        self.assertTrue(log[-1].pair)
        self.assertEqual(film.check()[1], 231137)
