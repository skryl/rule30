from itertools import product
import unittest

from research.compass_bell_seven_sound.census.compass_bell_aperture_seven_sound_census import (
    audit, check, circuit, controls, install, power, raw, replay,
)


class Census(unittest.TestCase):
    def test_every_small_word(self):
        for n in range(8):
            times = set()
            cases = set()
            for cells in product("01", repeat=n):
                v = "".join(cells)
                p, q = check(v, 0), check(v, 1)
                self.assertEqual(p.age, q.age)
                self.assertNotIn(p.age, times)
                times.add(p.age)
                self.assertNotEqual(p.contact, q.contact)
                self.assertEqual(p.permits, q.permits)
                for z in (p, q):
                    cases.add((z.contact, z.permits))
                    self.assertEqual(z.candidate, 24*n+61)
                    self.assertEqual(z.active+len(z.tape), z.candidate)
                    self.assertEqual(z.halted, power(z.population))
                    self.assertEqual(z.halted, z.contact and z.permits)
            if n >= 3:
                self.assertEqual(len(cases), 4)

    def test_generated_halvings(self):
        for n in (14, 30, 62):
            self.assertTrue(check("1"*n, 0).halted)
            self.assertFalse(check("1"*n, 1).halted)
            ghost = check("1"*(n-2)+"00", 0)
            self.assertTrue(ghost.contact)
            self.assertTrue(ghost.tape)
            self.assertFalse(ghost.halted)

    def test_gate(self):
        audit()
        for n in range(3):
            lengths = set()
            for cells in product("01", repeat=n):
                v = "".join(cells)
                lengths.add(len(controls(v)))
                for q in (0, 1):
                    self.assertEqual(circuit(v, q), q and check(v, 0).permits)
            self.assertEqual(len(lengths), 1)
        v = "111"
        self.assertFalse(circuit(v, 1))

    def test_cones(self):
        for pins in ((), (1,), (0, 0)):
            row0, _, _, i = install(pins, 0, 0xCAB)
            row1, _, _, _ = install(pins, 1, 0xCAB)
            self.assertEqual(row0 ^ row1, 1 << i)
            for q in (0, 1):
                event = replay(pins, q, 0xCAB)
                self.assertEqual(event.face is not None, pins == (0, 0) and q == 1)

    def test_slot_positions(self):
        for v, j in (("000", 3), ("110", 3), ("100", 11)):
            w, z = raw(v, 0), raw(v, 1)
            self.assertEqual([i for i, ab in enumerate(zip(w, z)) if ab[0] != ab[1]],
                             [j, 8*(2+len(v))+4])
            self.assertEqual(w[(2+len(v))*8+4:-8:8], "0"+v+"1")
        with self.assertRaises(ValueError):
            raw("012", 1)
        with self.assertRaises(ValueError):
            raw("0", 2)
