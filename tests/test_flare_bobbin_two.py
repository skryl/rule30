from collections import Counter
import unittest

from research.flare.bobbin_two.flare_bobbin_two import FIRST, POINTER, SECOND, SUPPORT, inputs, install, replay, stock
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan
from research.forward_loom_bobbin.suffix.forward_loom_bobbin_suffix import pack


class BobbinTwo(unittest.TestCase):
    def test_two_banks(self):
        seen = set()
        for s in inputs():
            q, z = s.write, stock(s)
            self.assertEqual(scan(0, pack(0, s)), s)
            self.assertNotIn(z, seen)
            seen.add(z)
            self.assertEqual([i for i, p in enumerate(POINTER) if z >> p & 1], [q])
            for i, bank in enumerate((FIRST, SECOND)):
                self.assertEqual(tuple(j for j, p in enumerate(bank[q]) if z >> p & 1),
                                 s.ones[i:i+1])
            self.assertEqual((z ^ SUPPORT[q]).bit_count(), len(s.ones))
        self.assertEqual(len(seen), 155)

    def test_all_traces(self):
        traces = [replay(0, pack(0, s)) for s in inputs()]
        self.assertEqual(Counter(t.source for t in traces),
                         {"empty": 61, "cycle": 37, "closed": 57})
        self.assertEqual(Counter(t.upper for t in traces),
                         {None: 94, 60: 56, 1292: 1, 302: 1, 148: 1, 170: 1, 247: 1})

    def test_long_zero_gaps(self):
        for engine in ("auto", "python"):
            for n in (0, 13):
                for tape in ("", "00000", "010000", "001000", "0000100001", "000011"):
                    padded = "0"*55+tape+"0"*150
                    self.assertEqual(install(n, padded), install(n, tape))
                    self.assertEqual(replay(n, padded, backend=engine),
                                     replay(n, tape, backend=engine))

    def test_invalid(self):
        for s in (State(0, (2, 0, 3)), State(10, ()), State(1, (-1,))):
            with self.assertRaises(ValueError):
                stock(s)
        with self.assertRaises(ValueError):
            install(0, "10101")
