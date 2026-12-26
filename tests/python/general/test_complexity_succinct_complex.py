from itertools import product
from random import Random
from unittest import TestCase, skipUnless

from research.general.complexity import addressed, balanced
from research.general.complexity.succinct import Copies, Join, Lit, bit, decode, encode
from research.general.complexity.succinct_complex import (
    Circuit, Patch, RECORD, SPELL, coded_size, expand, fields, finger, quantified, train,
)
from research.general.orbits.orbits import EXE


def action(v, state):
    for c in v:
        state = finger.UPDATE[int(c)][state]
    return state


def references(circuit):
    """All NOR oracle answers in parallel, most significant address first."""
    n = 1 << circuit.inputs
    wires = []
    for i in range(circuit.inputs):
        batch = n >> (1+i)
        wires.append(int(("0"*batch+"1"*batch) * (1 << i), 2))
    mask = (1 << n)-1
    for a, b in circuit.gates:
        left = wires[a] if a < len(wires) else 0
        right = wires[b] if b < len(wires) else 0
        wires.append(mask ^ (left | right))
    return format(wires[circuit.output], f"0{n}b")


class SuccinctProduct(TestCase):
    def test_record(self):
        self.assertEqual(len(finger.START), 36)
        rename = (0, 3, 2, 4, 1)
        for i in range(5):
            for x in (0, 1):
                self.assertEqual(action(fields(x, 0), i), i)
            for op, word in SPELL.items():
                sequence = "".join(fields(int(b), 1) for b in word)
                target, _ = balanced.act(balanced.BLOCKS[op], i)
                self.assertEqual(action(sequence, rename[i]), rename[target])

    def test_trees(self):
        r = Random(30)
        for m, g in product(range(6), range(8)):
            # Include repeated arguments, missing wires and forward references.
            gates = tuple((r.randrange(m+j+2), r.randrange(m+j+2)) for j in range(g))
            for o in {0, max(0, m+g-1), m+g+1}:
                c = Circuit(m, gates, o)
                u, v = c.words()
                self.assertEqual((u.width, v.width), ((1+(1 << m))*c.stride,)*2)
                self.assertLess(c.start, c.stride)
                self.assertEqual(coded_size(u), len(encode(u)))
                self.assertEqual(coded_size(v), len(encode(v)))
                for i in range(1 << m):
                    j = c.start+c.stride*i
                    self.assertEqual(bit(u, j), c.reference(i))
                    self.assertEqual((bit(v, j-1), bit(v, j), bit(v, j+1)), (0, 1, 0))
                self.assertEqual(bit(v, c.start+c.stride*(1 << m)), 0)

    def test_whole_row(self):
        a = Join(Lit("01"), Copies(2, Lit("1")))
        b = Join(Copies(3, Lit("1")), Lit("0"))
        q = Patch.print(a, b)
        self.assertEqual(q.tick, 277992)
        self.assertEqual(q.site, -115069)
        self.assertEqual(q.data.width, 36+9586+RECORD*4)
        for w in (q.data, q.mask):
            self.assertEqual(coded_size(w), len(encode(w)))
            self.assertEqual(w, decode(encode(w)))
        r = q.row()
        commands = "".join(fields(int(x), int(y)) for x, y in zip(expand(a), expand(b)))
        self.assertEqual(r, finger.install(commands+"0"))
        self.assertFalse(any(x == y == "1" for x, y in zip(expand(q.data), expand(q.mask))))
        for j in range(-1, 43):
            p = -6591-9586*j
            self.assertEqual(q.at(p), r[p])
        self.assertEqual((r[r.start-1], r[1]), (0, 0))
        with self.assertRaises(ValueError):
            Patch.print(Lit("0"), Lit(""))

    def test_validate(self):
        for x, y, result in (("", "", 0), ("0101", "1011", 1), ("0101", "1111", 0)):
            self.assertEqual(Patch.print(Lit(x), Lit(y)).validate(), result)
        data = Copies(2, Lit("01"))
        pulse = train(3, 1, 0)
        p = Patch.print(data, pulse)
        bits = expand(p.data)
        for j in (1, 20000, len(bits)-1):
            changed = bits[:j]+str(1-int(bits[j]))+bits[j+1:]
            with self.assertRaises(ValueError):
                Patch(Lit(changed), p.mask).validate()

    def test_pulse(self):
        w = train(4, 6, 2)
        self.assertEqual(expand(w), "001000"*4+"000000")
        for offset in (-1, 6):
            with self.assertRaises(ValueError):
                train(4, 6, offset)

    def test_matrix(self):
        # Compare every octet address to the original, independently
        # implemented mixed-radix table. Out-of-range padded digits are idle.
        for matrix in ("0", "1", "x", "~x"):
            for moves in ([], [("all", "x")], [("exists", "x")]):
                c = quantified(matrix, moves)
                source = addressed.low(matrix, moves)
                self.assertEqual(c.inputs, 8+4*len(moves))
                if matrix == "x" and moves:
                    self.assertEqual(len(c.gates), 1958)
                output = references(c)
                label = 2
                for j in range(1 << (c.inputs-3)):
                    t, s = divmod(j, 32)
                    w = source.bases[-1]
                    op = source.at(t*w+s) if s < w and t < 13 else "I"
                    for k, b in enumerate(SPELL[op]):
                        b = int(b)
                        self.assertEqual(int(output[j*8+k]), b)
                        label = action(fields(b, 1), label)
                self.assertEqual(int(label == 1), source.stream_check())

    def test_deep(self):
        c = quantified("x", [("all", "x")])
        u, v = c.words()
        p = Patch.print(u, v)
        self.assertEqual((coded_size(p.data), coded_size(p.mask)), (408924570, 440446))
        self.assertEqual(p.data.width.bit_length(), 7886)
        for i in [0, 1, 17, 255, 3691, 4095]:
            j = c.start+c.stride*i
            a = c.reference(i)
            self.assertEqual((bit(u, j), bit(v, j)), (a, 1))
            for r in (4, 5, 8, 9):
                self.assertEqual(p.at(-6591-j*RECORD-r*9586), a if r in (4, 9) else 1)
            self.assertEqual(p.at(-6591-(j+1)*RECORD-5*9586), 0)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_replay(self):
        for x, y, result in (("0101", "1011", 1), ("0001", "1011", 1), ("0101", "1111", 0)):
            engine, answer = Patch.print(Lit(x), Lit(y)).replay()
            self.assertIn(engine, ("avx2", "avx512"))
            self.assertEqual(answer, result)
