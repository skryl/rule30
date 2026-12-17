from dataclasses import replace
from itertools import islice
from unittest import TestCase

from research.double.live_mod import double_live_mod as mod
from research.general.orbits.orbits import sample
from research.two.halve.two_halve import STRIDE, WORD


def levels(visits):
    return [(t, s.x+s.y, s.pc.phase, s.pc.fast) for t, s in visits
            if s.pc.label == "test" and s.pc.fresh and not s.pc.half]


class ModularTest(TestCase):
    def test_physical_dispatch_without_tables(self):
        c = mod.SEVEN
        row = mod.install(c, 2, 2, word=31)
        ticks = STRIDE*28*5+256
        visits = mod.observe(c, 2, row, ticks, "python")
        self.assertEqual(visits[-1][0], 5947)
        self.assertEqual(visits[-1][1].label, "stop")
        # Eliminate all branch and halt information from the observer.
        hidden = replace(c, fast=(False, False), reload=((0,)*7,)*2,
                         accept=((False,)*7,)*2)
        self.assertEqual(visits, mod.observe(hidden, 2, row, ticks))
        _, taps = sample(row, [(2304+58+128*i, 1, 1) for i in range(3)])
        self.assertEqual(taps, ["1", "0", "1"])
        _, raw = sample(row, ((t, -64, len(WORD)) for t in range(ticks+1)),
                        flip=(5946, 1))
        self.assertNotIn(WORD, raw)

    def test_two_swaps_and_terminal(self):
        visits = mod.replay(mod.SEVEN, 4, 4, word=0xA3)
        self.assertEqual(levels(visits), [(0, 4, 0, False), (17408, 2, 7, True),
                                          (34816, 3, 7, True)])
        self.assertEqual(visits[-1][0], 48699)
        self.assertEqual(visits[-1][1].pc.label, "reject")
        for n in range(4):
            v = mod.replay(mod.SEVEN, 3, n)
            self.assertEqual(v[-1][1].pc.label, "stop" if n in (1, 2) else "reject")

    def test_even_modulus_five_credit(self):
        c = mod.Code(5, 0, (True, True, False),
                     ((1, 2, 0, 0), (2, 1, 2, 1), (0, 2, 1, 0)),
                     ((False,)*4, (False,)*4, (False, False, True, False)))
        v = mod.replay(c, 2, 2)
        self.assertEqual(levels(v), [(0, 2, 0, True), (9728, 5, 8, False)])
        self.assertEqual((v[-1][1].pc.label, v[-1][1].x), ("stop", 2))
        with self.assertRaises(ValueError):
            replace(c, credit=4)
        with self.assertRaises(ValueError):
            mod.replay(c, 2, 3)

    def test_static_map_on_many_tables(self):
        for period in (1, 2, 4, 7, 8):
            for credit in (3, 5, 11):
                c = mod.Code(credit, 0, (True, False, True),
                             tuple(tuple((2*i+q+1) % 3 for i in range(period))
                                   for q in range(3)),
                             tuple(tuple(bool((i+q) % 2) for i in range(period))
                                   for q in range(3)))
                atlas = list(islice(mod.maps(c), 10))
                for n in range(1, 513):
                    k, q, active = 0, c.initial, n
                    while True:
                        gate, target = mod.decision(c, atlas[k], (n >> k) % (2*period))
                        residue = active//2 % period
                        self.assertEqual(target, c.reload[q][residue])
                        if active % 2:
                            self.assertEqual(gate, c.accept[q][residue])
                            break
                        self.assertEqual(gate, c.fast[target])
                        active = (c.credit if c.fast[q] else 1)*(active//2)
                        k, q = k+1, target

    def test_repeating_growth_cycle(self):
        c = mod.SEVEN
        for r in range(1, 6):
            n = active = 2*64**r
            rates = []
            for k, atlas in enumerate(islice(mod.maps(c), 5*r)):
                i = (n >> k) % (2*c.modulus)
                rates.append(c.fast[atlas[i][1]])
                active = (3 if rates[-1] else 1)*(active//2)
            self.assertEqual(active, 81**r*2**(r+1))
            self.assertEqual(rates, [False, True, True, True, True]*r)
