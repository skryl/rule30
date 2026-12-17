import itertools
import random
import unittest
from hashlib import sha256

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, index, rows
from research.double_relay_bobbin_track.symbolic import double_relay_bobbin_track_symbolic as tape
from research.double_relay.bobbin_universal.double_relay_bobbin_universal import PROGRAM
from research.double_relay.bobbin_universal_binary.double_relay_bobbin_universal_binary import Binary, encode, read, replay, specimen
from research.double_relay.bobbin_weave_counter.double_relay_bobbin_weave_counter import EXAMPLE, State, encode as cells


class UniversalBinary(unittest.TestCase):
    def test_exact_layout_against_explicit_maximum(self):
        rng = random.Random(173)
        for table in [(("halt",),), (("incX", 0),), (("decY", 0, 0),), EXAMPLE]:
            a, b = Binary(table), Layout(rows(table))
            self.assertEqual((a.B, a.N, a.lanes), (b.B, b.N, b.lanes))
            self.assertEqual(tuple(a.table), b.table)
            self.assertEqual(tuple(a.width), b.width)
            for _ in range(100):
                i = rng.randrange(a.N)
                self.assertEqual(a.bit(i), b.bit(i))

    def test_sparse_input_and_readout(self):
        a = Binary(EXAMPLE)
        for pc, x, y in itertools.product(range(4), range(7), range(7)):
            s = State(pc, x, y)
            w = encode(a, s)
            expected = tuple(map(index, cells(s)))
            self.assertEqual(tape.read(a, w), expected)
            self.assertEqual(tape.initial(a, expected).bits, w.bits)
            self.assertEqual(read(a, w).state(), s)
        with self.assertRaises(ValueError):
            encode(a, State(-1, 0, 0))
        with self.assertRaises(ValueError):
            read(a, tape.initial(a, (0, 0))).state()

    def test_passes_against_explicit_letters(self):
        start = State(0, 1, 0)
        a = Binary(EXAMPLE)
        sparse = replay(a, encode(a, start), 100)
        direct = tape.replay(EXAMPLE, start, 100)
        for (n, r, z), (m, s, v) in zip(sparse, direct, strict=True):
            self.assertEqual((n, r.word.bits, r.word.blocks, r.commands, r.sweeps),
                             (m, s.word.bits, s.word.blocks, s.commands, s.sweeps))
            if not v:
                self.assertIsNone(z)
            else:
                self.assertEqual((z.pc, z.phase, z.width), (v[0].pc, v[0].phase, len(v)))
                self.assertEqual(z.marks, tuple(next(i for i, c in enumerate(v) if getattr(c, k))
                                  for k in ("first", "middle", "x", "y")))
        self.assertEqual(r.word.bits, 0)

    def test_full_interpreter_first_decrement(self):
        a, w = specimen()
        self.assertEqual((len(a.table), a.B, a.N), (224328, 2097152, 3518437309546496))
        self.assertEqual(a.lengths, (12, 12, 8, 8, 12, 28147498476371972, 0, 0))
        self.assertEqual(8*w.bits, 29514819791333967790080)
        start = State(3, 823543, 0)
        self.assertEqual(read(a, w).state(), start)
        for tick, r, z in replay(a, w, 65):
            if 0 < tick < 65:
                self.assertNotEqual(z.phase, "start")
                self.assertEqual(z.width, 1 << 21)
        self.assertEqual((tick, r.sweeps), (65, 1572))
        self.assertEqual(z.state(), start.step(PROGRAM))
        self.assertEqual(z.state(), State(4, 823542, 0))
        self.assertEqual(sha256(str(r.commands).encode()).hexdigest(),
                         "c0d26f712102a07e4edcd22c9bb383c8ff701effae7abbc3df517cbff0a34c23")

    def test_same_table_zero_and_nonzero(self):
        a = Binary()
        zero = State(3, 0, 1)
        nonzero = State(3, 1, 1)
        self.assertEqual(PROGRAM[3][0], "decX")
        for s, limit in [(zero, 2), (nonzero, 8)]:
            for tick, _, z in replay(a, encode(a, s), limit):
                if 0 < tick < limit:
                    self.assertNotEqual(z.phase, "start")
            self.assertEqual(z.state(), s.step(PROGRAM))
        self.assertNotEqual(zero.step(PROGRAM).pc, nonzero.step(PROGRAM).pc)


if __name__ == "__main__":
    unittest.main()
