"""Repeated Reel Z handoff, independent Forward gates and complete X returns."""

import itertools
import unittest

from research.forward.overview.forward_gate import command
from research.general.orbits.orbits import EXE, sample
from research.track.spool import spindle as s
from research.track.spool import spindle_burst as b
from research.track.spool import spindle_thread as t


def expected(initial, ops, controller, cycles, edit=None):
    q = initial
    for i in range(cycles):
        value = q
        q ^= int(edit == i)
        raw = [str(q)+"001"]
        for code in (controller if i else ops):
            q = (code >> q) & 1
            raw.append(str(q)+"001")
        yield t.Sweep(s.letters(str(value)), s.records(str(value)), s.letters(str(value)),
                      value, tuple(raw), s.letters(str(q)))


class Thread(unittest.TestCase):
    def test_generator(self):
        for u in ((), (1,), (2, 3)):
            first = t.periodic_prefix(u, 1)
            self.assertEqual(len(first), t.stride(len(u)))
            self.assertEqual(first[16:], t.panel(u))
            p = (len(first), t.ticks(len(u)), int(first[::-1], 2))
            self.assertEqual(t.periodic_prefix(u, 3), b.compile_parts((p,)*3))
            self.assertTrue(t.periodic_prefix(u, 4).endswith(t.periodic_prefix(u, 3)))

    def test_disjoint_slots(self):
        n, u = 5, (2, 1, 3, 0, 1)
        stock = [2]*n
        base = t.layout(0, stock, u, 3)
        for i in range(n):
            alt = stock[:i]+[1]+stock[i+1:]
            row = t.layout(0, alt, u, 3)
            changed = [base.start+k for k, (a, b) in enumerate(zip(row.data, base.data))
                       if a != b]
            self.assertTrue(changed)
            self.assertTrue(all(-456*(i+1) <= v < -456*i for v in changed))
        row = t.layout(1, stock, u, 3)
        self.assertEqual([base.start+k for k, (a, b) in enumerate(zip(row.data, base.data))
                          if a != b], [555, 556])

    def test_scalar(self):
        args = (1, (1,), (2,), 2)
        _, rows = t.replay(*args, backend="python", edit=1)
        self.assertEqual(rows, list(expected(*args, edit=1)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_arbitrary_gates(self):
        for gate, bit, operand in itertools.product(range(16), range(2), range(2)):
            ops = (command(gate, operand),)
            ctl = ((bit+operand+gate) % 4,)
            _, rows = t.replay(bit, ops, ctl, 4)
            self.assertEqual(rows, list(expected(bit, ops, ctl, 4)))
            self.assertEqual(rows[0].emission, s.letters(str((gate >> (2*bit+operand)) & 1)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_live_edit(self):
        for ops, u in (((), ()), ((1, 2, 1), (1, 2, 2)), ((0, 2, 3, 1), (1, 0, 2, 3))):
            _, normal = t.replay(1, ops, u, 9)
            self.assertEqual(normal, list(expected(1, ops, u, 9)))
            for i in (0, 3, 8):
                _, trial = t.replay(1, ops, u, 9, edit=i)
                self.assertEqual(trial, list(expected(1, ops, u, 9, edit=i)))
                self.assertEqual(trial[:i], normal[:i])
                self.assertEqual(trial[i].pin, normal[i].pin)
                self.assertNotEqual(trial[i].registers[0], normal[i].registers[0])
                if ops == (1, 2, 1):
                    self.assertTrue(all(a.pin != b.pin for a, b in zip(trial[i+1:], normal[i+1:])))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_arbitrary_west(self):
        for ops in ((), (1,), (0, 1, 2), (3, 2, 1, 3, 1)):
            for initial in (0, 1):
                payload = "1010"
                code = tuple(part for c in (None, 1, 0, 1, 0) for part in b.high(c, True, True))
                row = t.finite(initial, ops, code)
                n = len(ops)
                stop, end = t.ticks(n), 549-t.stride(n)
                raw = [(stop, end+stop-len(row.data)+t.stride(n)+8, len(row.data)-t.stride(n)-8)]
                raw += [(stop+24*r+17, end+stop-15*r-10, 8) for r in range(5)]
                _, samples = sample(row, raw)
                self.assertEqual(samples[0], b.compile_parts(code))
                z = "".join(q[::-1] for q in samples[1:] if q[6] != q[7])
                value = next(expected(initial, ops, (), 1)).emission
                self.assertEqual(z, s.letters(payload if value[1] == "1" else "0"))

    def test_invalid(self):
        for args in ((0, (), (1,), 1), (2, (), (), 1), (0, (4,), (0,), 1), (0, (), (), 0)):
            with self.assertRaises(ValueError):
                t.layout(*args)
        with self.assertRaises(ValueError):
            t.replay(0, (), (), 1, edit=1)


if __name__ == "__main__":
    unittest.main()
