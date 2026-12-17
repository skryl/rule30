"""Vertical status, arbitrary contact lag, and recurring false positives."""
import unittest

from research.compass_bell.overview.compass_bell import Target, launch
from research.compass_bell.duet.compass_bell_duet import EXAMPLE
from research.compass_bell.trio.compass_bell_trio import STATUS, decode, observe, phases, wait, windows
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import words
from research.watch_head.pilot.watch_head_pilot import BASE, P, seed


class BellTrio(unittest.TestCase):
    def test_phases(self):
        data = phases("python")
        self.assertEqual([r for r, v in enumerate(data) if v[:3] == "100"], [2, 3])
        self.assertEqual([r for r, v in enumerate(data) if v == "1001"], [3])
        self.assertEqual(data, phases())
        with self.assertRaises(ValueError):
            decode("101")

    def test_labels(self):
        observed = set()
        for mark in range(4):
            p = Target(EXAMPLE.program, mark)
            for j in range(8):
                for w in words(2):
                    k = launch(p, 35, j, w)
                    triple = phases()[k % 13][:3]
                    self.assertEqual(decode(triple), (w[:1] or None, bool(w) and p.armed(j)))
                    observed.add(triple)
        self.assertEqual(observed, set(STATUS))

    def test_lag(self):
        for mark in range(2):
            p = Target(EXAMPLE.program, mark)
            for j in range(2):
                for w in ("", "0", "1"):
                    s = launch(p, 0, j, w)
                    for h in range(26):
                        actual = h + wait(j, h)
                        self.assertLess(actual+4, h+32)
                        start = (P*(s+64**j)+1+actual) % 26
                        _, bits = sample(BASE, windows(start), "python")
                        self.assertEqual("".join(bits), phases()[s % 13])

    def test_empty_installation(self):
        initial = seed(launch(EXAMPLE, 0, 0, ""))
        _, bits = sample(initial, windows(64)+windows(96), "python")
        self.assertEqual("".join(bits), "10001001")
        self.assertFalse(observe(EXAMPLE, "")[1][0].marked)

    def test_program_payload(self):
        _, log = observe(EXAMPLE, "1", packed=True)
        self.assertEqual([e.triple for e in log], ["011", "100", "000"])
        self.assertEqual(log[1].tick, 232138298145)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_native(self):
        _, rows = observe(EXAMPLE, "1", full=True)
        self.assertEqual(rows, observe(EXAMPLE, "1")[1])
        self.assertEqual([r.triple for r in rows], ["011", "100", "000"])
        self.assertEqual([r.tick for r in rows], [1, 1671969, 1678113])
        self.assertEqual([r.site for r in rows], [10, 1671978, 1678122])


if __name__ == "__main__":
    unittest.main()
