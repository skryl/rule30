"""Literal operands, generated writes, single-cell edits and real downstream states."""

from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.general.packets.relay import expand
from research.general.weighted.weighted import reference, TRIT
from research.track.spool import spindle_axle_dial as dial


def expected(program, b, change=None):
    b ^= change == -1
    states = str(b)
    trits = computed = ""
    for i, (f, d) in enumerate(program):
        ops = dial.MICRO[f][:3].translate(str.maketrans("012", "ABM"))
        q, _ = reference(ops, b)
        trits += str(q)
        computed += str(d ^ (q == 2))
        b = f >> (2*b+(d ^ (i == change))) & 1
        states += str(b)
    return trits, computed, states, str(b)


def advance(x, ticks):
    for _ in range(ticks):
        x ^= x >> 1 | x >> 2
    return x


class Dial(unittest.TestCase):
    def test_word(self):
        for direct, d, q in product(range(2), range(2), range(3)):
            words = dial.DIRECT if direct else dial.OPERANDS
            data = expand(words[d])
            self.assertEqual(len(data), 362)
            arrival = int((data+TRIT.states[q])[::-1], 2)
            offset = 82 if direct else 113
            self.assertEqual(data[offset], str(d))
            if not direct:
                self.assertEqual(advance(arrival, 168) >> 113 & 1, d)
            active = advance(arrival, 173-direct)
            self.assertEqual(active >> 113 & 1, d ^ (not direct and q == 2))
            for flip in range(2):
                z = advance(active ^ flip << 113, 67+direct)
                rho = ((0, 2, 1), (1, 2, 0))[d ^ (not direct) ^ flip][q]
                self.assertEqual(z & 65535, int(TRIT.states[rho][::-1], 2))

    def test_truth_table(self):
        for f, b, d in product(range(16), range(2), range(2)):
            data = dial.record(f, d)
            self.assertEqual(len(data), 2644)
            self.assertEqual(data[-1227], str(d))
            arrival = int((data+TRIT.states[b])[::-1], 2)
            z = advance(arrival, 821)
            self.assertEqual(z >> (2644-1227) & 1, int(expected([(f, d)], b)[1]))
            for flip in range(2):
                out = advance(z ^ flip << (2644-1227), 931)
                value = f >> (2*b+(d ^ flip)) & 1
                self.assertEqual(out & 65535, int(TRIT.states[value][::-1], 2))

    def test_locality(self):
        program = [(6, 1), (6, 0), (6, 1)]
        a = dial.layout("00100", "101", program)
        for i, (op, d) in enumerate(program):
            other = program[:i]+[(op, 1-d)]+program[i+1:]
            b = dial.layout("00100", "101", other)
            start = a.register-2644*i-1340
            self.assertEqual(a.row[start+113], d)
            self.assertEqual(b.row[start+113], 1-d)
            self.assertEqual(a.row.start, b.row.start)
            delta = [a.row.start+k for k, (x, y) in enumerate(zip(a.row.data, b.row.data, strict=True))
                     if x != y]
            self.assertTrue(all(start <= i < start+362 for i in delta))
        for entry in [(-1, 0), (16, 0), (6, 2)]:
            with self.assertRaises(ValueError):
                dial.record(*entry)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for complete eight-phase boards")
    def test_trace(self):
        for program in ([(6, 1), (6, 0), (6, 1)], [(op, op % 2) for op in range(16)], []):
            bits = "".join(str(d) for _, d in program)
            choices = (None, -1, 0, len(program)//2, len(program)-1) if program else (None, -1)
            for b, change in product(range(2), choices):
                r = dial.replay(f"00{b}00", "101", program, change=change)
                self.assertEqual(r.generated, str(b))
                self.assertEqual((r.literals, r.stored), (bits, bits))
                self.assertEqual((r.incoming, r.written, r.states, r.output), expected(program, b, change))


if __name__ == "__main__":
    unittest.main()
