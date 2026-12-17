import itertools
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.pipe.watch_head_pipe import PERIOD, STEP, State, code, columns, counter, memory, replay, start


def bits(n):
    return itertools.product((0, 1), repeat=n)


class Pipe(unittest.TestCase):
    def test_all_inputs(self):
        for x in bits(7):
            s = State(*x)
            self.assertEqual(columns(s), s.advance().word)
            _, trace = replay(s, 8, "0101100", left="100")
            for q, w, e in zip(trace, trace[1:], trace[2:]):
                self.assertEqual(w.a, 1-q.a)
                self.assertEqual((w.y, w.z), (q.y ^ (1-q.a), q.z ^ q.a))
                changed = w.z if q.a else w.y
                self.assertEqual(w.second, changed)
                self.assertEqual((e.u, e.v), (w.u ^ changed, w.v ^ (1-changed)))
            f = trace[4]
            self.assertEqual(f.bits[:5], x[:5])
            self.assertEqual(f.r, s.r ^ s.a ^ s.u ^ (s.y | s.z))
            if s.a:
                self.assertEqual(trace[3].r, s.r ^ ((1-s.y) | s.u))

    def test_gate_and_low_bits(self):
        for x in bits(4):
            s = start(*x)
            _, trace = replay(s, 8)
            first, second, branch, back = (trace[i] for i in (1, 2, 4, 8))
            self.assertEqual(first.bits[:6], (1, 1-s.y, s.z, s.z, s.z, s.r))
            self.assertEqual(second.u, first.u ^ first.y)
            self.assertEqual(branch.r, s.r ^ ((1-first.y) | first.u))
            self.assertEqual(branch.t, s.t ^ (1-branch.r))
            self.assertEqual(back, start(s.y, s.z, s.r, s.t ^ (s.y | s.z)))

    def test_single_written_bit(self):
        for x in bits(5):
            s = State(*x, 0, 0)
            q = s.advance().advance()
            for j in (2, 3):
                _, changed = sample(s.row(), [(2*STEP, 2*STEP, 2)], flip=(STEP, STEP+j))
                k = int(j == s.first)
                self.assertEqual(changed, [f"{q.v ^ k}{q.u ^ k}"])

    def test_two_independent_operands(self):
        for y, z, r, t in bits(4):
            s = start(y, z, r, t)
            _, (w,) = sample(s.row(), [(STEP, STEP-2, 53)])
            for a, b in bits(2):
                # Independent changes in a copy of the handover row.
                # All rays below the retained suffix are immaterial here.
                data = list(w)
                data[5], data[3] = str(a), str(b)
                _, output = sample(Row("".join(data), -2), [(3*STEP, 3*STEP-1, 1)])
                self.assertEqual(output, [str(r ^ ((1-a) | b))])

    def test_flipped_branch(self):
        for args in bits(4):
            s = start(*args)
            _, pair = sample(s.row("001101"), [(2*PERIOD, 2*PERIOD-2, 2)],
                             flip=(PERIOD, PERIOD-1))
            self.assertEqual(pair, [f"{1 ^ s.t ^ (s.y | s.z)}{1-s.r}"])

    def test_arbitrary_payloads(self):
        for y, z, old in bits(3):
            for i in (0, 1, 2, 3):
                _, d, hits = memory(y, z, i, old, 2, "0101100", left="1110")
                self.assertEqual(hits, [0, PERIOD << (i+(y | z)), 2*PERIOD << (i+(y | z))])
                self.assertGreaterEqual(d, 2+i)
                if i == 0:
                    self.assertEqual(d, 2)

    def test_unbounded_counter_examples(self):
        for y, z in bits(2):
            counter(y, z, 1, 2)
            self.assertEqual(code(y, z, 1).start, -4*(PERIOD << (y | z)))

    def test_python(self):
        for y, z in bits(2):
            replay(start(y, z), 2, backend="python")

    def test_errors(self):
        with self.assertRaises(ValueError):
            start(2, 0)
        with self.assertRaises(ValueError):
            replay(start(1, 1), 0)
        with self.assertRaises(ValueError):
            memory(0, 1, -1, 0)
        with self.assertRaises(ValueError):
            memory(0, 1, 0, 2)
        with self.assertRaises(ValueError):
            code(0, 1, -1)
