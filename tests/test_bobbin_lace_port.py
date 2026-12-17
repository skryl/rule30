import unittest
from itertools import product

from research.bobbin.lace_port.bobbin_lace_port import ACCEPT, actions, due, script, states, stationary, verify
from research.general.duet_clock.duet_clock import replay
from research.general.orbits.orbits import EXE


class PortTests(unittest.TestCase):
    def test_decision_action(self):
        for a, b in product("01", repeat=2):
            maps = actions(a, b)
            self.assertEqual(len(maps), 20+40*int(a)+20*int(b))
            for bad in (0, 1):
                regs = list(states(maps, 2*bad))
                self.assertEqual(regs[2], 2*bad+int(a))
                self.assertEqual(regs[3] % 2, int(a == "0" and b == "1"))
                self.assertTrue(all(s//2 == (bad or a != b) for s in regs[3:]))

    def test_symbol_trace(self):
        for n in range(5):
            words = [''.join(w) for w in product("01", repeat=n)]
            for a, b in product(words, repeat=2):
                _, k, t = verify(a, b)
                self.assertEqual(t, due(220*n+34+75*a.count("1")) if a == b else None)
                self.assertLess(k, len(script(a, b)))

    def test_registers(self):
        for a, b in product("01", repeat=2):
            maps = actions(a, b)[:4] + [ACCEPT]
            _, log = replay(maps, extra=0x59)
            self.assertEqual([v[-1] for v in log[1:]], list(states(maps)))

    @unittest.skipUnless(EXE.is_file(), "requires native orbit_fast")
    def test_stationary_return(self):
        self.assertEqual(stationary([ACCEPT])[1], due(0))
        self.assertIsNone(stationary(["0000"])[1])
