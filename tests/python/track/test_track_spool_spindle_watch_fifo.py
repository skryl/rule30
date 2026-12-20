"""Exercise the physical queue, its programmable delay and both intervention sites."""

import itertools
import random
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_burst as burst
from research.track.spool import spindle_watch_fifo as fifo
from research.track.spool import spindle_watch_four as four


def advance(z, t):
    for _ in range(t):
        z ^= (z >> 1) | (z >> 2)
    return z


class PhysicalQueue(unittest.TestCase):
    def test_local_maps(self):
        for (w, t, p), f in zip(fifo.GATES, fifo.ACTIONS, strict=True):
            for q, u in itertools.product(range(7), range(1 << (2*t-w))):
                z = (u << (15+w))+(fifo.WORDS[q] << w)+p
                self.assertEqual(advance(z, t) % 32768, fifo.WORDS[int(f[q])])

    def test_adapter(self):
        for mask, p in enumerate(fifo.ADAPTERS):
            for a, b, u in itertools.product(range(2), range(2), range(128)):
                pair = (0x800 if b else 0x600)+(128 >> (a ^ b))
                z = (u << 38)+(pair << 26)+p
                q = 3+((mask >> (2*a+b)) & 1)
                self.assertEqual(advance(z, 15) % 32768, fifo.WORDS[q])

    def test_compiler(self):
        rng = random.Random(177)
        for x, y in itertools.product(range(7), repeat=2):
            for table in ("".join(str(y if i == x else i) for i in range(7)),
                          "".join(str(y if i == x else x if i == y else i) for i in range(7)),
                          "".join(str(rng.randrange(7)) for _ in range(7))):
                path = fifo.compile_map(table)
                self.assertEqual(len(path), 105)
                result = "0123456"
                for k in path:
                    result = "".join(fifo.ACTIONS[k][int(i)] for i in result)
                self.assertEqual(result, table)

    def test_finite_patch(self):
        for n in range(4):
            period = (fifo.GATES[5],)*n+fifo.COMPACT
            stock = burst.compile_parts(period*6)
            self.assertEqual(stock, four.ring((), period, len(stock)))
            self.assertTrue(burst.compile_parts(period*7).endswith(stock))

    def check_delay(self, n, r, hold=0, backend="auto"):
        _, trace = fifo.compact(9, n, backend, edit=r, hold=hold)
        for pos, reading in enumerate(trace):
            k, i = divmod(pos, n+1)
            self.assertEqual(reading.tick, k*(34+14*n)+14*i)
            self.assertEqual(reading.site, -k*(21+10*n)-10*i)
            if k < r or (k == r and i <= hold):
                expected = "01" if k % 2 else "1"
            else:
                expected = {r: "00", r+1: "0"}.get(k, "")
            self.assertEqual(reading.tape, expected)
            self.assertEqual(reading.empty, not expected)
            self.assertEqual(reading.raw[9]+reading.raw[13], expected.ljust(2, "0"))
            self.assertEqual(reading.raw[12], "0" if len(expected) == 2 else "1")

    def test_delay(self):
        self.check_delay(2, 3, 1, "python")
        for i in range(5):
            self.check_delay(4, 5, i)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the extended replay")
    def test_long(self):
        _, trace = fifo.compact(128, edit=121)
        self.assertEqual([r.tape for r in trace], ["1", "01"]*61+["0"]+[""]*6)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the extended replay")
    def test_program(self):
        for tape in fifo.TAPES:
            _, trace = fifo.machine(tape, ["6543210", "6342051", "4432101"])
            q = fifo.TAPES.index(tape)
            for p, reading in zip(("0123456", "6543210", "6342051", "4432101"), trace):
                q = int(p[q])
                self.assertEqual(reading.tape, fifo.TAPES[q])
        _, trace = fifo.cyclic("1", ["01", ""], 6)
        self.assertEqual([r.tape for r in trace], ["1", "01"]*3+["1"])
        _, trace = fifo.cyclic("1", ["01", "", "0", "1"], 6)
        self.assertEqual([r.tape for r in trace], ["1", "01", "1", "0", "", "", ""])
        with self.assertRaisesRegex(ValueError, "exceeds"):
            fifo.cyclic("11", ["10"], 1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the extended replay")
    def test_watch(self):
        for a, b, mask in itertools.product(range(2), range(2), range(16)):
            signal = (a, b, "222", mask)
            _, trace = fifo.compact(4, signal=signal)
            on = (mask >> (2*a+b)) & 1
            expected = ["01", "1", "01", "1", "01"] if on else ["00", "0", "", "", ""]
            self.assertEqual([r.tape for r in trace], expected)
        for gates in ("222", "1222122"):
            _, altered = fifo.compact(5, 1, signal=(1, 0, gates, 10), switch=True)
            _, other = fifo.compact(5, 1, signal=(1, 1, gates, 10))
            self.assertEqual(altered, other)

    def test_validation(self):
        for options in ({"delay": -1}, {"edit": 8}, {"edit": 1, "hold": 1},
                        {"switch": True}, {"signal": (0, 1, "222", 16)}, {"edit": 2}):
            with self.assertRaises(ValueError):
                fifo.compact(**options)
        with self.assertRaises(ValueError):
            fifo.cyclic("10", [], 3)
        with self.assertRaises(ValueError):
            fifo.compile_map("0182345")
