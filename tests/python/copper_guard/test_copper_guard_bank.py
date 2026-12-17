from unittest import TestCase

from research.copper_guard.bank.copper_guard_bank import (
    exhaustive, inverse, native_input, period, program, replay, request,
    source, suffix, traces, unpack,
)


class TestGuardBank(TestCase):
    def test_every_small_program(self):
        self.assertEqual(exhaustive(7), 1538)

    def test_program_only(self):
        self.assertEqual(request("01110", 2), request("01000", 2))
        self.assertEqual(request("11", 0), request("00", 0))
        self.assertEqual(request("11", 1), "010101")
        self.assertEqual(inverse("01"), "1110110101")
        self.assertEqual(program("1").rules[0], "1101")
        self.assertEqual(program("0").rules[0], "0011")
        for m in range(1, 20):
            a, b = program("0"*m), program("1"*m)
            self.assertEqual(tuple(map(len, a.rules)), tuple(map(len, b.rules)))
            self.assertEqual(sum(map(len, a.rules)), 5*m*m+12*m+1)
            self.assertEqual(period("0"*m), period("1"*m))

    def test_many_addresses(self):
        t = "0001011001101001"
        z = [source(t, i) for i in range(len(t))]
        self.assertEqual(len({(x.tick, x.origin, x.due) for x in z}), 1)
        for i, rec in enumerate(z):
            self.assertEqual(rec.phase, 5*i+1)
            self.assertEqual(rec.first[0], t[i])
            self.assertEqual(rec.second[0], t[i])
            self.assertEqual(rec.drained is None, t[i] == "1")

    def test_two_full_moving_periods(self):
        expected = {"0": (-16, 17177560319, 17177560292),
                    "1": (-19, 137419958072, 137419958057)}
        for t, rows in traces(1):
            self.assertEqual(suffix(t, 0, rows), expected[t])
            for edit in (False, True):
                _, hits = replay(expected[t][2], backend="python", edit=edit)
                self.assertEqual(hits, () if int(t) ^ edit else (330,))
            rows[-1] ^= 1 << 127
            with self.assertRaises(AssertionError):
                suffix(t, 0, rows)

    def test_bounds(self):
        for t, i in (("", 0), ("1", 1), ("01", -1)):
            with self.assertRaises(ValueError):
                source(t, i)
        with self.assertRaises(ValueError):
            native_input(3)
        with self.assertRaises(ValueError):
            list(unpack(2, "0 0"))
