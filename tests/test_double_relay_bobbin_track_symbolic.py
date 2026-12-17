import random
import unittest
from hashlib import sha256

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row, index, letter, rows
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import (
    Word, advance, chunks, drain, initial, read, replay, source_bit,
)
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.double_relay.bobbin_weave_counter.double_relay_bobbin_weave_counter import EXAMPLE, State


class TrackSymbolicTests(unittest.TestCase):
    def test_small_code(self):
        alphabet = rows(EXAMPLE)
        self.assertEqual(len(alphabet), 4*312)
        for i in range(len(alphabet)):
            self.assertEqual(index(letter(i)), i)
        self.assertEqual(index(letter(312+104+52+26+25)), 519)

    def test_layout(self):
        a = Layout((Row("prefix", True, (1,), (0, 2)),
                    Row("broadcast", True, (0,), (1,)), Row("halt", False, (), ())))
        p = a.literal()
        self.assertEqual(len(p), a.N)
        for lane, (m, offset) in a.lanes.items():
            for s in a.symbols:
                if a.ok(lane, s):
                    z = (offset-s) % m
                    raw = "".join(("1" if r > 0 else "0")*abs(r) for r in a.pick(m, z))
                    self.assertEqual(raw, p[z::m])
        for m in (a.B, 4*a.B, 8*a.B):
            for z in range(m):
                self.assertEqual(a.prior_ones(m, z), p[z::m].count("1"))
        rng = random.Random(30)
        for _ in range(1024):
            i = rng.randrange(a.N)
            self.assertEqual(a.bit(i), int(p[i]))
        with self.assertRaises(ValueError):
            read(a, Word(42))

    def test_literal_broadcast(self):
        # Exhaustively consume every bit in each cyclic generation. No
        # selector or cell-level pass is used to build the comparison word.
        a = Layout((Row("broadcast", True, (0,), (0,)),))
        p = a.literal()
        rules = track(p).program.rules
        self.assertEqual(tuple(map(len, rules)), a.lengths)
        rng = random.Random(896)
        for q, rule in enumerate(rules):
            for i in rng.sample(range(len(rule)), min(len(rule), 128)):
                self.assertEqual(a.rule_bit(q, i), int(rule[i]))
        u = initial(a, (0,))
        v = advance(a, u)
        self.assertEqual((a.B, a.N, u.bits, v.word.bits), (16, 139776, 280128, 839744))
        self.assertEqual((v.sweeps, v.commands), (8, 17870560))
        tape = encode("".join(chunks(u, p)))
        phase = cost = 0
        for _ in range(16):
            n = len(tape)
            cost += n
            tape = "".join(rules[(phase+i) % 8] for i, b in enumerate(tape) if b == "1")
            phase = (phase+n) % 8
        self.assertEqual((phase, cost), (0, v.commands))
        self.assertEqual(tape, encode("".join(chunks(v.word, p))))
        for i in rng.sample(range(len(tape)), 1024):
            self.assertEqual(source_bit(a, v.word, i), int(tape[i]))
        self.assertEqual(read(a, v.word), (0,))

    def test_halt(self):
        a = Layout((Row("halt", False, (), ()),))
        p = a.literal()
        m = track(p)
        u = initial(a, (0,))
        v = advance(a, u)
        last = drain(v.word)
        phase = cost = 0
        tape = "".join(chunks(u, p))
        for _ in range(v.sweeps+last.sweeps):
            self.assertTrue(tape)
            cost += 20*len(tape)+phase*8*(a.N-1)*tape.count("1")
            phase, tape = m.turn(phase, tape)
        self.assertEqual((cost, tape), (v.commands+last.commands, ""))
        self.assertEqual(last.word.bits, 0)

    def test_two_counters(self):
        ticks = []
        for t, z, cells in replay(EXAMPLE, State(0, 2, 0), 100):
            if not cells or cells[0].phase == "start":
                ticks.append((t, z.sweeps))
        self.assertEqual(ticks, [(0, 0), (11, 178), (25, 404), (42, 678), (62, 1000),
                                 (64, 1033), (90, 1451), (91, 3247)])
        self.assertEqual(z.word.bits, 0)
        self.assertEqual(sha256(str(z.commands).encode()).hexdigest(),
                         "39d6ae78401dab7251411b349f7284083a5d95c9d426f1338fdf99c277a763ed")
