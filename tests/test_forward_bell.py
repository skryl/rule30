"""Immediate real readings, internal scans and qualified Bell columns."""
import unittest

from research.compass_bell.overview.compass_bell import Target, encode_program, gain
from research.compass_bell.duet.compass_bell_duet import cadence, extra, scale
from research.compass_bell.trio.compass_bell_trio import decode
from research.forward.bell import forward_bell as fb
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


EXAMPLE = Target(Program(("1", "", "", "")), 1)


class ForwardBell(unittest.TestCase):
    def read(self, p, word, n=3, z=0):
        r = fb.observe(p, word, n, z)
        fb.validate(p, word, r)
        self.assertEqual((r.visits[0].start, r.visits[0].tick), (32, 53))
        for e in r.visits+r.scans:
            self.assertIn(e.tick+2-e.start, range(3, 29))
            for k, b in enumerate(e.bits):
                key = (r.strip.install+e.tick+k, e.site-e.tick-k, 1)
                self.assertEqual(r.strip.samples[key], b)
        return r

    def test_words(self):
        seen = set()
        p = Target(Program(("", "", "")), 1)
        for word in words(2):
            r = self.read(p, word)
            self.assertEqual(len(r.visits), len(word)+1)
            self.assertFalse(r.pulses or r.scans)
            seen.update(e.bits for e in r.visits)
        self.assertEqual(seen, {"000", "001", "011", "010", "100"})

    def test_written_one(self):
        r = self.read(EXAMPLE, "1")
        self.assertEqual([e.bits for e in r.visits], ["011", "100", "000"])
        self.assertEqual([e.tick for e in r.visits], [53, 1674023, 1809205])
        self.assertEqual([(e.tick, e.bits) for e in r.scans], [(2881, "000")])
        self.assertEqual(r.pulses, [fb.Pulse("1", 39730, 105267, 1674016)])
        self.assertEqual(len(r.strip.contacts), 8)
        self.assertEqual(len(r.strip.samples), 47569)
        if EXE.is_file():
            self.assertTrue(fb.verify(r))

    def test_written_zero(self):
        p = Target(Program(("0", "")), 1)
        r = self.read(p, "1")
        self.assertEqual([e.bits for e in r.visits], ["011", "010", "000"])
        self.assertEqual(r.pulses[0].home, 1645344)
        self.assertFalse(any(e.bits.startswith("1") for e in r.visits))

    def test_extra_probe(self):
        # The delayed terminal can already be the end power.
        self.assertEqual(extra(157), 0)
        self.assertEqual(self.read(EXAMPLE, "", z=157).align, 1)

    def test_early_bound(self):
        p = Target(Program(("111",)), 0)
        r = self.read(p, "1", n=1, z=1)
        self.assertEqual(decode(r.visits[0].bits), ("1", True))
        self.assertFalse(r.pulses or r.scans or r.strip.contacts)

    def test_payment(self):
        for z in (0, 1, 2, 157, encode_program(EXAMPLE)):
            rate = 128*scale(z)
            for k in (1, 2, 3, 4, 5, 31, 101):
                h = scale(z) << (6*k)
                for fresh in (True, False):
                    for bit in "01":
                        m = cadence(EXAMPLE, z, k, fresh, bit)[0]
                        delta = gain(EXAMPLE, z, k, fresh, bit)
                        self.assertGreaterEqual(delta, 6*h)
                        self.assertEqual(m*2*h, rate*delta)
                        self.assertLess(abs(rate-m), 64*rate)

    def test_limits(self):
        for n, z, budget in ((0, 0, 1000), (3, -1, 1000), (1, 0, 2), (3, 0, 1000)):
            with self.assertRaises(ValueError):
                fb.observe(EXAMPLE, "1", n, z, budget)
        with self.assertRaisesRegex(ValueError, "budget exhausted"):
            fb.observe(EXAMPLE, "1", 3, 0, 30000)


if __name__ == "__main__":
    unittest.main()
