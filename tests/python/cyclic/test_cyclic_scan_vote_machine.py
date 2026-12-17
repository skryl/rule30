import unittest
from itertools import product

from research.cyclic.scan.cyclic_scan import PIN
from research.cyclic.scan_vote_machine.cyclic_scan_vote_machine import layout, parse, replay, seed, source
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


def literal(a, b, digits):
    return f"000{a}{b}"+"".join("0"+d+"000" for d in digits)


class VotingSourceTest(unittest.TestCase):
    def test_source(self):
        for a, b in product(range(2), repeat=2):
            for w in words(6):
                v = literal(a, b, w)
                self.assertEqual(parse(v), (a, b, w))
                queued, halted = source(v)
                self.assertEqual(queued, "1"*(a+b)+"10000"*w.count("1"))
                self.assertEqual(halted, a+b+int("1" in w) < 2)
        for v in ("", "0", "00100", "0000010000", "00000z"):
            with self.assertRaises(ValueError):
                source(v)

    def test_room(self):
        for m, k in product(range(9), range(18)):
            q = layout(m, k)
            self.assertEqual(q.normal % 26, 0)
            self.assertGreaterEqual(q.width-29, 30*k+1)
            self.assertEqual(q.origin-q.station, 31+15*k)
            self.assertEqual(q.decision-q.s, 15*k)

    def test_all_inputs_and_overrides(self):
        for a, b in product(range(2), repeat=2):
            word = literal(a, b, "")
            for e in range(2):
                z = replay(word, backend="python", edit="scan" if e else None)
                self.assertEqual(z.history, ((a, b, 0),))
                self.assertEqual(z.output, int(a+b+e >= 2))
                self.assertEqual(z.first, None if z.output else 14035)
        for mode in ("a", "b"):
            self.assertEqual(replay("00011", edit=mode).first, 14035)
        self.assertEqual(replay("00011", priority=True).first, 14009)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_live_scan(self):
        a, b = literal(0, 1, "1"), literal(0, 1, "0")
        q = layout(1, 1)
        self.assertEqual((q.origin, q.decision, q.normal), (141783, 14525, 460538))
        self.assertEqual(seed("1", ((0, 1),)).data[:q.width],
                         seed("0", ((0, 1),)).data[:q.width])
        z = replay(a)
        self.assertEqual((z.history, z.output, z.first), (((0, 1, 1),), 1, None))
        z = replay(b)
        self.assertEqual((z.history, z.output, z.first), (((0, 1, 0),), 0, 460611))
        z = replay(a, edit="scan", extra="0101")
        self.assertEqual(z.history, ((0, 1, 1), (0, 1, 0), (0, 1, 0)))
        self.assertEqual(z.first, 461157)


if __name__ == "__main__":
    unittest.main()
