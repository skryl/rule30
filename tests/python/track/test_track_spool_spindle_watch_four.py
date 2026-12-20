"""Independent truth-table and physical replay tests of the four-state port."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_burst as burst
from research.track.spool import spindle_duet as duet
from research.track.spool import spindle_watch as watch
from research.track.spool import spindle_watch_four as four


def raw(q):
    return f"{four.WORDS[q]:012b}"[::-1]


def advance(z, t):
    for _ in range(t):
        z ^= (z >> 1) | (z >> 2)
    return z


class Pair(unittest.TestCase):
    def test_primitives(self):
        for table, code in four.CHIPS:
            for q, u in itertools.product(range(4), range(32)):
                z = ((4096*u+four.WORDS[q]) << 23)+code
                self.assertEqual(advance(z, 14) % 4096, four.WORDS[int(table[q])])
        for f, code in enumerate(four.OUTLETS):
            for q, u in itertools.product(range(4), range(16)):
                z = ((4096*u+four.WORDS[q]) << 22)+code
                self.assertEqual(f"{advance(z, 15) % 256:08b}"[::-1], duet.byte((f >> q) & 1))

    def test_all_maps(self):
        paths = four.compiler()
        self.assertEqual(len(paths), 256)
        for table, path in paths.items():
            self.assertEqual(len(path), 3)
            for q in range(4):
                z = four.WORDS[q]
                for w, t, code in path:
                    z = advance((z << w)+code, t) % 4096
                self.assertEqual(z, four.WORDS[int(table[q])])

    def test_ring(self):
        for prefix, period in (((four.ADAPTER,), four.LATCH),
                               ((), four.compiler()["0321"]+four.compiler()["3330"])):
            for n in (1, 3, 11):
                parts = prefix+period*n
                count = sum(w for w, _, _ in parts)
                self.assertEqual(four.ring(prefix, period, count), burst.compile_parts(parts))

    def check_loop(self, a, b, gates="222", edit=None, backend="auto"):
        _, trace = four.replay(a, b, 6, backend, gates=gates, edit=edit)
        x = a ^ ((len(gates)//4) % 2)
        d = b
        for g in gates:
            d = (int(g) >> d) % 2
        c = x ^ d
        self.assertEqual(trace.pair, duet.byte(c)+("0001" if d else "0110"))
        self.assertEqual(len(trace.ports), 13)
        for i, port in enumerate(trace.ports):
            self.assertEqual(port, raw(2*x+(x ^ c)))
            self.assertEqual(port[11]+port[8], f"{x}{c}")
            if i == 12:
                break
            self.assertEqual(trace.probes[i], str(c if i % 2 else x ^ c))
            if i == edit:
                self.assertTrue(x if i % 2 else c)
                if i % 2:
                    c ^= 1
                else:
                    x ^= 1
            if i % 2:
                x ^= c
            else:
                c ^= x
        return trace

    def test_scalar(self):
        self.check_loop(0, 1, edit=3, backend="python")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_control(self):
        for a, b, gates in itertools.product(range(2), range(2), ("222", "1222122", "03013120221")):
            self.check_loop(a, b, gates)
        nominal = self.check_loop(0, 1)
        for edit in (0, 2, 3, 5, 8, 9):
            altered = self.check_loop(0, 1, edit=edit)
            self.assertEqual(nominal.ports[:edit+1], altered.ports[:edit+1])
            for old, new in zip(nominal.ports[edit+1:], altered.ports[edit+1:]):
                self.assertNotEqual(old, new)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_program(self):
        for n, f in enumerate(range(16)):
            ops = list(four.compiler())[16*n:16*(n+1)]
            for a, b in itertools.product(range(2), repeat=2):
                _, trace = four.replay(a, b, ops=ops, out=f)
                q = 2*a+b
                self.assertEqual(trace.ports[0], raw(q))
                for table, port in zip(ops, trace.ports[1:]):
                    q = int(table[q])
                    self.assertEqual(port, raw(q))
                self.assertEqual(trace.output, duet.byte((f >> q) & 1))

    def test_independence(self):
        target = four.ring((four.ADAPTER,), four.LATCH, 256)
        for a in (0, 1):
            r, s = (four.layout(a, b, target, "2222222") for b in (0, 1))
            u = watch.width(1)
            self.assertEqual([i+r.start for i, (x, y) in enumerate(zip(r.data, s.data)) if x != y],
                             [u+6, u+7])

    def test_validation(self):
        for kwargs in ({"ops": ["012"]}, {"ops": [], "out": 16}, {"edit": 6}, {"gates": "42"}):
            with self.assertRaises(ValueError):
                four.replay(0, 1, **kwargs)
