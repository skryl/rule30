import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.two.five_rearm.two_five_rearm import Command
from research.two.five_toffoli.two_five_toffoli import Loop, Switch, gate, program, replay, reuse, setup


FAST = INVERSE_EXE.is_file() and EXE.is_file()


class ToffoliTest(unittest.TestCase):
    def test_literal_inputs_and_guards(self):
        y, t = setup(0, 0, 0, tape="101")
        self.assertEqual(t, 4096)
        for a, c, q in itertools.product(range(2), repeat=3):
            x, u = setup(a, c, q, tape="101")
            self.assertEqual(t, u)
            self.assertEqual([j for j in range(-3, 2*t+1) if x[j] != y[j]],
                             [k for k, b in ((0, a), (3, c), (2*t, q)) if b])
            raw = gate(a, c, q, tape="101", backend="python", right="1010101")
            self.assertEqual(raw, f"{a^(q & (1-c))}1{q}{c}10{1-q}0{q}1")

    def test_switch_literal_independence(self):
        tape = "01011010111010101010110101"
        z = Switch().load(tape, "python")
        for a, b, c, d in itertools.product(range(2), repeat=4):
            command = Switch(a, b, c, d)
            w = command.load(tape, "python")
            self.assertEqual([i for i in range(-len(z), 0) if z[i] != w[i]],
                             [i for i, v in zip((-12, -3, -2, -1), (a, b, c, d)) if v])
            for q, g in itertools.product(range(2), repeat=2):
                x = Row(w+str(q)+str(g), -len(w), right="110100")
                _, (raw,) = sample(x, [(14, -14-len(tape), len(tape)+2)], "python")
                val = a ^ ((q | d) & (1-b) & (1-c))
                self.assertEqual(raw, tape+str(val)+"1")

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_joint_reuse(self):
        for a, c, q, mode in itertools.product(range(2), repeat=4):
            z, v = reuse(a, c, q, mode, right="011100")
            self.assertEqual(z[:5], f"{a^(q & (1-c))}1{q}{c}1")
            self.assertEqual(v, int(z[0]) & ((int(z[2]) | int(z[3])) == mode))
        self.assertEqual(reuse(0, 0, 1, target="1")[1], 1)

    def test_sizing(self):
        for a, b, n in [(0, 0, 0), (12, 50, 1), (2**900, 2**701, 0)]:
            loop = Loop.tuned(Switch(), a, Switch(1), b, n)
            self.assertEqual(loop.period, loop.a.cells+loop.b.cells+56+2*loop.pad)
            self.assertEqual(loop.period, loop.a.ticks+loop.b.ticks+28+loop.pad)
        with self.assertRaises(ValueError):
            Switch(c=2)
        with self.assertRaises(ValueError):
            setup(0, 0, 0, multiple=0)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_stationary_edited_phase(self):
        loop = Loop(Switch(), Command(0, 1, 0), Switch(1), Command(0, 2, 0))
        self.assertEqual(loop.period, 13052)
        self.assertTrue(program(loop, 4).endswith(program(loop, 3)))
        x, y = (replay(loop, q, 4, right="1110110") for q in range(2))
        self.assertEqual([a.outgoing for a in x], [1, 0, 1, 0])
        self.assertEqual([a.outgoing for a in y], [0, 1, 0, 1])
        for a in x+y:
            self.assertEqual(a.first, a.second)
            self.assertEqual(a.borrow, a.outgoing)
            self.assertEqual(a.low, 15*a.borrow)
            self.assertEqual(a.high, 63*a.borrow)
        changed = replay(loop, 0, 4, right="1110110", flip=(2, -12))
        self.assertEqual(changed, x[:2]+y[2:])

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_arithmetic(self):
        for a, b in ((0, 64), (11, 0), (14, 21)):
            loop = Loop.tuned(Switch(), a, Switch(), b)
            for q in range(2):
                rows = replay(loop, q, 3)
                for r in rows:
                    self.assertEqual(r.first, q)
                    self.assertEqual(r.second, r.borrow)
                    self.assertEqual(r.low+1-q, a+4**(loop.a.k+1)*r.borrow)
                    self.assertEqual(r.high+1-r.borrow, b+4**(loop.b.k+1)*r.outgoing)
                    q = r.outgoing


if __name__ == "__main__":
    unittest.main()
