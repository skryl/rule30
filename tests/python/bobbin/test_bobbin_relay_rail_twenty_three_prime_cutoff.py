from itertools import product
import os
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_cutoff as cutoff

NATIVE = cutoff.cascade.flag.EXE.is_file()
LARGE = NATIVE and os.environ.get("RULE30_PRIME_CUTOFF") == "1"


class PrimeCutoff(TestCase):
    def setUp(self):
        self.program = cutoff.tally.compile_terms(())

    def test_limits(self):
        for mode, term in cutoff.MODES.items():
            for k in (-1, term.limit+1):
                with self.assertRaises(ValueError):
                    cutoff.install(self.program, {}, "101", k, mode)
        self.assertEqual(len(cutoff.ENTRANCE), 18886)
        self.assertEqual(cutoff.cascade.prime.route("02", 2), (2, 3))

    def test_calibration(self):
        pads = [cutoff.calibrate(i) for i in range(4096)]
        self.assertEqual((min(pads), max(pads)), (0, 53))
        for i, p in enumerate(pads):
            lo, hi = (cutoff.load(t, i+3*p) for t in cutoff.PAIR)
            self.assertEqual(lo >> 27, 0)
            self.assertEqual(lo ^ hi, 1 << 27)

    def test_pins(self):
        raw = cutoff.install(self.program, {}, "000", 2)
        labels = (-57, -289, -521, raw.row.start+1, raw.row.start)
        for bits in product((0, 1), repeat=5):
            board = cutoff.install(self.program, {}, "".join(map(str, bits[:3])), 2,
                                   d=bits[3], e=bits[4])
            self.assertEqual(board.probes, raw.probes)
            self.assertEqual((board.row.left, board.row.right), ("0", "0"))
            self.assertEqual(tuple(board.row[i] for i in labels), bits)
            mask = int(board.row.data, 2) ^ int(raw.row.data, 2)
            self.assertEqual(mask, sum(d << -i for d, i in zip(bits, labels)))

    @skipUnless(NATIVE, "build orbit_fast")
    def test_gate(self):
        for k, count in ((0, 0), (3, 2), (3, 3), (8, 0), (8, 7), (8, 8), (8, 9), (8, 14)):
            bits = "1"*count + "0"*(14-count)
            for d, e in product((0, 1), repeat=2):
                board = cutoff.install(self.program, {}, bits, k, d=d, e=e)
                _, (seen, out) = board.observe()
                self.assertEqual(seen, f"{1-e}{1-d}{int(count < k)}")
                self.assertEqual(int(out), e ^ (d & (count >= k)))
                if k == count == 3:
                    _, (raw, changed) = board.observe(flip=True)
                    self.assertEqual(raw, seen)
                    self.assertEqual(int(changed), int(out) ^ d)

    @skipUnless(NATIVE, "build orbit_fast")
    def test_ends(self):
        for mode in ("wide", "coupled", "isolated"):
            k = cutoff.MODES[mode].limit
            for count in (0, k-1, k, k+6):
                bits = "1"*count + "0"*(k+6-count)
                board = cutoff.install(self.program, {}, bits, k, mode)
                _, data = board.observe()
                high = int(k <= count)
                if mode == "wide":
                    self.assertEqual(data, [str(high)])
                elif mode == "coupled":
                    self.assertEqual((data[0][0], data[1]), ("1", str(high)))
                    self.assertEqual(data[0][1:] == "00", bool(high))
                else:
                    self.assertEqual(data[0][1:], f"{high}0")
                    self.assertEqual(int(data[1]), int(data[0][0]) ^ high)
                    self.assertNotEqual(board.observe(flip=True)[1][1], data[1])

    @skipUnless(LARGE, "set RULE30_PRIME_CUTOFF=1 for weighted formulas")
    def test_weighted(self):
        program = cutoff.tally.compile_terms((("~x", 2),))
        for x in (0, 1):
            board = cutoff.install(program, {"x": x}, "1", 2, d=1, e=1)
            _, (seen, out) = board.observe()
            self.assertEqual((seen, out), (f"00{x}", str(x)))
