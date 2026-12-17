from itertools import product
from unittest import TestCase

from research.copper.chant.copper_chant import age
from research.copper.fugue.copper_fugue import LOOP, TERMINAL, geometry, latch, tiles, tracks
from research.copper.loom.copper_loom import base, field
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.orbits.orbits import first


class TestFugue(TestCase):
    def test_all_tiles(self):
        for payload in ("0", "00001", "101"):
            program = latch(payload).program
            for top, foot in tiles(payload):
                end = list(program.states(top, 8))[-1]
                self.assertEqual(end[1], foot)
            a, b = tracks(payload, TERMINAL, LOOP)
            self.assertEqual(a, b)

    def test_histories(self):
        for payload, word in product(("00001", "10101"), ("0", "00", "11", "101", "0111")):
            tape = encode(word)
            states = list(latch(payload).program.states(tape, 401))
            heads = "".join(w[0] for _, w in states)
            for k in range(8, 401, 8):
                a, b = tracks(payload, tape, heads[:k])
                good = states[k] == (0, TERMINAL)
                self.assertEqual(a == b, good)
                if not good:
                    continue
                g = geometry(payload, tape, heads[:k])
                launch = g.period * (age(k, TERMINAL) - age(0, tape))
                later = g.period * (age(k+1, states[k+1][1]) - age(0, tape))
                self.assertEqual(g.first, g.second)
                self.assertLess(g.moment+10, launch)
                self.assertLess(launch+1, g.due)
                self.assertLess(g.due, later)

    def test_every_single_bit_mutation(self):
        for payload in ("0", "10101"):
            for i in range(80):
                w = LOOP * 2
                bad = w[:i] + str(1-int(w[i])) + w[i+1:]
                for tail in ("", LOOP):
                    a, b = tracks(payload, TERMINAL, bad + tail)
                    self.assertNotEqual(a, b)

    def test_small_physical_stations(self):
        for a, b in ((1, 2), (2, 1), (1, 1)):
            row = field(a, b)
            first_bit = 10, base(min(a, b)) + 10
            d = 50 + 572 * min(a, b)
            for edit in (False, True):
                result = first(row, "00", d+20, site=2, vertical=True,
                               flip=first_bit if edit else None)[1]
                self.assertEqual(result, d if ((a == b) ^ edit) else None)
