import unittest
from unittest.mock import patch

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track_lyric.path.track_lyric_path import append_address, append_offsets
from research.track_lyric.path.track_lyric_path import UNIT, PIN, address, common, echo, idle, leap, pack, pin, witness


class RawPath(unittest.TestCase):
    def test_echo(self):
        row = Row("1101011", start=-6, left="110")
        n = 14
        for rate, phase in [(1, 0), (5, 3)]:
            dates = [(1 << n)+v for v in range(n+3)]
            queries = [(v, 0, 5) for v in range(n+1)]
            queries += [(t, echo(t, 0, 14, rate, phase), 5) for t in dates]
            _, raw = sample(row, queries, "python")
            want = [raw[v] if v <= n and v % rate == phase else "00000"
                    for v in range(n+3)]
            self.assertEqual(raw[n+1:], want)
            self.assertIn("1", "".join(want))

    def test_crossing(self):
        # Start with a single high at historical age 3 and translate
        # the origin so the current right front is at zero.
        age = 3
        row = Row("1", start=-age)
        for n in range(14, 17):
            times = [(1 << n)+v for v in range(-3, 4)]
            windows = [(t+age, t-(t.bit_length()-1)-1, 3) for t in times]
            self.assertEqual(sample(row, windows, "python")[1], ["000"]*7)

    def test_large_coordinates(self):
        # Arithmetic only. No enormous Rule 30 simulation is hidden here.
        first = 3*UNIT+PIN
        self.assertEqual(first, 1642420)
        t = (1 << first)+first
        self.assertEqual(pin(t), (1 << first)-8)
        self.assertEqual(pin(t+1), t+1+first)
        self.assertEqual(pin(t, first+1), t+first+first+1)

    def test_address(self):
        offsets = list(range(32))*(UNIT//32)
        table = pack(offsets)
        self.assertEqual(len(table), 327680)
        for d in [*range(64), PIN-1, PIN, PIN+1, UNIT-1]:
            for shift in [0, UNIT, UNIT << 89]:
                self.assertEqual(address(table, d+shift), -8 if d == PIN else -UNIT-d%32)

    def test_coverage(self):
        # Every triple remains inside the three supplied western slots.
        for d in [0, 1, UNIT-1]:
            self.assertGreaterEqual(-UNIT-31-d, -3*UNIT)
            self.assertLess(-UNIT+d, 0)
        self.assertLess(593396+168, 12+16*37098)
        self.assertGreaterEqual(593396+168, 12+16*37097)

    def test_witness_layout(self):
        with patch("research.track_lyric.path.track_lyric_path.sample", return_value=("test", ["1"])) as probe:
            self.assertEqual(witness("0"*(2*UNIT)), ("test", "1"))
            row, windows, _ = probe.call_args.args
            self.assertEqual(windows, [(593396, 168, 1)])
            self.assertEqual(row.data[2*UNIT:2*UNIT+28], "0100110000000100000000000000")
            self.assertEqual(row.start, -2*UNIT)

    def test_common(self):
        # At phases 0 and 2 only the second 3-bit slice has a common low.
        samples = (["111", "001", "110"], ["001", "100", "001"],
                   ["101", "010"], ["100", "011"])
        with patch("research.track_lyric.path.track_lyric_path.UNIT", 3), patch("research.track_lyric.path.track_lyric_path.sample",
                side_effect=[("test", r) for r in samples]):
            self.assertEqual(common(["0"*12, "1"*12], widths=(3, 3)), [4, 1, 5])

    def test_leap(self):
        for n in [0, 1, 3, 100, 10**40]:
            t = n*UNIT+PIN
            self.assertEqual(leap(t), -8)
            self.assertEqual(leap(t-1), t+7)
            self.assertEqual(leap(t+1), t+9)
        with self.assertRaises(ValueError):
            leap(-1)

    def test_append_address(self):
        table = bytes(i % 256 for i in range(UNIT))
        for t in [0, 257, 8191, PIN, UNIT-1, UNIT+PIN, (UNIT << 100)+4753]:
            self.assertEqual(append_address(table, t), -8 if t % UNIT == PIN else -UNIT-t%256)
        with self.assertRaises(ValueError):
            append_address(table, -1)
        with self.assertRaises(ValueError):
            append_address(b"", 0)

    def test_append_contexts(self):
        from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import PREFIX_TAILS, REFERENCE_LATE
        names = {REFERENCE_LATE: "R", **{PREFIX_TAILS[v]: v for v in "01A"}}

        def frame(west, backend, drain, tail, mode, dest):
            self.assertTrue(drain)
            self.assertEqual((backend, mode), ("test", "high"))
            return names[tail]+west

        with patch("research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo._frame", side_effect=frame), \
                patch("research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo.prefix_stock", side_effect=lambda v, _: v), \
                patch("research.track_lyric.path.track_lyric_path.common", side_effect=lambda seq, *a, **kw: list(seq)):
            self.assertEqual(append_offsets("test"), "000 100 010 110 0AR 1AR ARR RRR".split())

    def test_invalid(self):
        for args in [(-1, 0), (0, 0, -1), (0, 0, 0, 0, 0), (0, 0, 0, 3, 3)]:
            with self.assertRaises(ValueError):
                echo(*args)
        for fn, args in [(address, (b"", 1)), (pack, ([0],)), (idle, ("1",)),
                         (witness, ("1",))]:
            with self.assertRaises(ValueError):
                fn(*args)
