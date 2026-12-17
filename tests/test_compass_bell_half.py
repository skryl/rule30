from unittest import TestCase

from research.compass_bell.overview.compass_bell import Target, encode_program, launch
from research.compass_bell.half.compass_bell_half import (
    TARGET, Scan, alarm, arithmetic, check, letters, physical, replay, source,
)
from research.compass_queue.half.compass_queue_half import race
from research.general.rule30.rule30 import Program, words


class TestCompassBellHalf(TestCase):
    def test_exhaustive(self):
        self.assertEqual(check(10), (2047, 1889))

    def test_record_interface(self):
        for size in range(1, 7):
            p = Target(Program(("",)*size), size//2)
            for z in (0, encode_program(p), 546782123):
                for w in words(4):
                    origin = launch(p, z, 0, w)
                    got = list(letters(arithmetic(p, z, w)))
                    want = []
                    for j, bit in enumerate(w+"$"):
                        t = launch(p, z, j, w[j:])-origin+(1 << (6*j))
                        want.append((t, None if bit == "$" else bit == "1",
                                     bit == "1" and p.armed(j)))
                    self.assertEqual(got, want)

    def test_chase_required(self):
        # Every input here leaves the same regular mode and flag.
        for n in range(1, 66):
            w = "0001"*n
            scan = Scan()
            result = race(scan.tokens(arithmetic(TARGET, 0, w)))
            self.assertEqual((scan.flag, scan.mode, scan.phase), (False, "runB", 0))
            self.assertEqual(result, n.bit_count() > 1)
            self.assertEqual(scan.result(result), source(w) is not None)

    def test_delayed_and_circulating(self):
        self.assertEqual(source("1"), 2)
        self.assertEqual(source("110"), 6)
        for w in ("1", "110", "0001000", "00010001000"):
            self.assertEqual(alarm(arithmetic(TARGET, 173, w)), w.startswith("1"))

    def test_ordinary_ticks(self):
        self.assertFalse(replay("", "python")[1])
        _, verdict, seen = replay("1")
        self.assertTrue(verdict)
        self.assertEqual([z.time for z in seen], [0, 1, 9, 25, 89])
        self.assertEqual(list(letters(iter(seen))), [(1, True, False), (89, None, False)])

    def test_invalid(self):
        for action in (lambda: alarm(iter(())), lambda: replay("1", width=2),
                       lambda: next(physical(0, 64, 0, {}))):
            with self.assertRaises(ValueError):
                action()
