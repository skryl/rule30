"""Read direction, carry and every digit from ordinary Rule 30 runs."""

from itertools import product
import unittest

from research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_search import (
    UNKNOWN, advance,
)
from research.general.lamp_stop import borrow_chain as chain, borrow_signed as signed
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


def expected(job, c):
    g, h = divmod((job.low, job.high)[c], 2)
    n = len(job.bits)
    base = 1 << n
    value = int(job.bits[::-1] or "0", 2)
    total = value+(h if g else -h)
    carry = int(not 0 <= total < base)
    control = job.opcode >> (carry+2*g) & 1
    mask = (base-1)*g

    def digits(x):
        return f"{x:0{n}b}"[::-1] if n else ""

    return control, signed.Reading(digits(value ^ mask), str(g)*n, digits(total % base ^ mask),
                                   g, carry, digits(total % base))


class Signed(unittest.TestCase):
    def test_resets_allow_unknown_east(self):
        for a, b, c in product(range(4), range(4), range(2)):
            mask = UNKNOWN | (1 << c)
            for d in signed.RESETS[a][b]:
                mask = advance(mask, int(d))
            key = signed.KEYS[(a, b)[c]]
            self.assertEqual(mask & ((1 << 24)-1),
                             sum(1 << (3*i+int(t)) for i, t in enumerate(key)))

    def test_words(self):
        for w, a in product(words(4), range(4)):
            job = signed.Adjust(w, 10, a, 3-a)
            for c in range(2):
                trace = chain.replay([job], c, backend="python")
                out, reading = expected(job, c)
                self.assertEqual(trace.signed_words, (reading,))
                self.assertEqual(trace.control, f"{c}{out}")
                self.assertEqual(trace.positions[-1], (32+4*len(w), -18-4*len(w)))

    def test_all_gates_and_branches(self):
        for a, b, c in product(range(4), range(4), range(2)):
            jobs = [signed.Adjust(w, k, a, b) for k in range(16) for w in ("00", "11", "100")]
            trace = chain.replay(jobs, c)
            for i, job in enumerate(jobs):
                out, reading = expected(job, c)
                self.assertEqual(trace.control[i:i+2], f"{c}{out}")
                self.assertEqual(trace.signed_words[i], reading)
                c = out

    def test_loop(self):
        jobs = [chain.parse(t) for t in "1,3,6=111 6:0 two=01 001 adjust=00".split()]
        for n in (1, 2, 4, 7):
            self.assertEqual(chain.stream(jobs, n), chain.code(jobs*n))
            self.assertEqual(chain.replay(jobs, laps=n), chain.replay(jobs*n))
        with self.assertRaises(ValueError):
            chain.stream([], 2)
        with self.assertRaises(ValueError):
            chain.install(jobs, 1, laps=2, stationary=True)

    def test_switching(self):
        n = 256 if EXE.is_file() else 5
        for flip in (None, 2):
            trace = chain.replay([signed.Adjust("0000")], 0, laps=n, flip=flip)
            self.assertEqual(trace.positions[-1], (48*n, -34*n))
            for i, r in enumerate(trace.signed_words):
                c = i % 2 ^ int(flip is not None and i >= flip)
                self.assertEqual(r, expected(signed.Adjust("0000"), c)[1])
                self.assertEqual(trace.control[i+1], str(1-c))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full stationary scans")
    def test_mixed_alarm(self):
        jobs = [chain.parse(t) for t in "two=010 1,3,10=1111 one=10".split()]
        a = chain.replay(jobs, stationary=True)
        b = chain.replay(jobs, stationary=True, flip=1)
        self.assertEqual((a.control, a.matches), ("1111", (24745,)))
        self.assertEqual((b.control, b.matches), ("1100", ()))
        self.assertEqual((a.signed_words[0].result, b.signed_words[0].result), ("0000", "0111"))
        self.assertEqual(a.positions, b.positions)
        self.assertEqual(a.date, b.date)
