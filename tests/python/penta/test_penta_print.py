from itertools import product
import unittest

from research.penta.print.penta_print import PACKETS, block, decode, job, program, replay, requests
from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import SLOTS


def calculate(payload, s, tape):
    phases = [s]
    tape_out = []
    for r in tape:
        append = ("10000", "10", "10000", "0", "".join(map(block, payload)))[r]
        for c in append:
            if c == "1":
                tape_out.append(s)
            s = (s+1) % 5
        phases.append(s)
    return phases, list(tape), tape_out


class PrintTests(unittest.TestCase):
    def test_all_commands(self):
        for m in ((), (1,), (0, 1, 2, 3, 4), (3, 2, 3)):
            for s, r in product(range(5), repeat=2):
                z = PACKETS[s]
                bit = []
                u = job(m, r)
                self.assertEqual(len(u), 64+41*len(m))
                for c in u:
                    part = SLOTS[int(c)]
                    bit.append(str((_evolve((z << 19) | part[0], 8) >> 10) & 1))
                    for v in part:
                        z = _evolve((z << 19) | v, 13)
                    z &= 255
                xs = [bit[23+41*i+5*j] for i in range(1+len(m)) for j in range(5)]
                seq = [f"{PACKETS[s]:08b}"[::-1], *u[:15:3], *xs, f"{z:08b}"[::-1]]
                phases, tape, _, out = decode(seq, len(m), 1)
                self.assertEqual((phases, tape, out), calculate(m, s, [r]))

    def test_complete_sweep(self):
        p, s, t = [2, 1], 3, [0, 1, 2, 3, 4]
        _, (phases, tape, slots, out) = replay(p, s, t)
        self.assertEqual((phases, tape, out), calculate(p, s, t))
        self.assertEqual(slots[-1], ("00000", "00010", "00100"))
        self.assertEqual(slots[-2], ("00000",)*3)

    def test_empty(self):
        for p, s, t in [([], 0, []), ([], 4, [3, 4]), ([3, 3], 2, [4, 3])]:
            _, (phases, tape, _, out) = replay(p, s, t)
            self.assertEqual((phases, tape, out), calculate(p, s, t))

    def test_geometry(self):
        for m, n in product(range(10), repeat=2):
            c = len(program([2]*m, 4, [4]*n))
            self.assertEqual(c, 8+(64+41*m)*n)
            ticks = [t for t, _, _ in requests(m, n)]
            self.assertEqual(ticks[-1], 196+39*c)
            self.assertEqual(ticks, sorted(ticks))
            self.assertEqual(len(ticks)-len(set(ticks)), n)
            self.assertEqual(len(set(requests(m, n))), len(ticks))
