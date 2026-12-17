import unittest
from collections import deque

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words
from research.track.aria import track_aria as aria


class Aria(unittest.TestCase):
    def test_orders(self):
        for k in (0, 1, 8, 40, 500):
            rank = 1 << (6*k)
            for size in range(1, 16):
                for tape in ("0"*size, "1"*size):
                    z = rank*(aria.body(tape)+1)
                    reset, flight, drift = aria.edges(k, z)
                    self.assertEqual(drift < flight, size <= 10)
                    self.assertLess(aria.S*z+3*aria.UNIT, reset)
                    self.assertLess(reset, min(flight, drift))
                    self.assertEqual([x % 7 for x in (reset, flight, drift)], [6, 5, 1])
                    self.assertLess(64*(max(flight, drift)+19), 65*aria.S*z)

    def test_literal(self):
        for word in words(4):
            if not word:
                continue
            queue = deque(aria.encode(word))
            stream, alarms = aria.check("010", word, 180, aria.contacts())
            rules = aria.latch("010").rules
            expected = []
            for k, command in enumerate(stream):
                z = (1 << (6*k))*(aria.body("".join(queue))+1)
                self.assertEqual(command.opening, aria.S*z)
                self.assertEqual(command.edges, aria.edges(k, z))
                if len(queue) <= 10:
                    expected.extend([3*k+1, 3*k+2, 3*k+3])
                bit = queue.popleft()
                self.assertEqual(command.head, int(bit))
                if bit == "1":
                    queue.extend(rules[k % 8])
            dates = sorted(x for c in stream for x in c.edges)
            self.assertEqual([t for _, t in alarms],
                             [dates[i]+aria.MARK for i in expected if i < len(dates)])

    def test_repeat(self):
        _, yes = aria.check("010", "00000", 360, aria.contacts())
        _, no = aria.check("010", "00100", 360, aria.contacts())
        self.assertEqual(len(yes), 149)
        self.assertEqual(yes[0][0], 198)
        self.assertEqual(no, [])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_strike(self):
        self.assertEqual(aria.contacts(True), aria.contacts())
        self.assertEqual(aria.contacts(True, "scalar"), aria.contacts())

    def test_bad(self):
        for rules, tape, n in (([], "1", 5), (["1"], "", 3), ([""], "0", 2),
                                (["1"], "1", -1)):
            with self.assertRaises(ValueError):
                list(aria.commands(rules, tape, n))


if __name__ == "__main__":
    unittest.main()
