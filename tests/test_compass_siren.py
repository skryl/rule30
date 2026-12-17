from itertools import product
from unittest import TestCase, skipUnless

from research.compass_bell.overview.compass_bell import Target
from research.compass.siren.compass_siren import FLAG, alarm, blink, body, encode, launch, lower, target, trace
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class TestSiren(TestCase):
    def test_packets(self):
        for w in words(5):
            self.assertNotIn("11", encode(w))
            for a in range(len(w)+1):
                self.assertTrue(alarm(encode(w[:a])+FLAG+encode(w[a:])))
        p = Target(Program(("101", "1111", "001")), 2)
        q = target(p)
        self.assertEqual((q.size, q.mark, q.padding), (12, 8, 16))
        self.assertEqual(q.program.rules[:4], (encode("101"), FLAG, FLAG, ""))
        self.assertEqual(q.program.rules[8:12], (FLAG, FLAG, FLAG, ""))

    def test_all_partial_pops(self):
        for m in range(1, 4):
            for rules in product(words(1), repeat=m):
                for mark in range(m):
                    p = Target(Program(rules), mark)
                    for w in words(2):
                        rows = list(trace(p, w, 64))
                        first = next((i for i, (q, v) in enumerate(p.program.states(w, 16))
                                      if q == mark and v.startswith("1")), None)
                        for i, row in enumerate(rows):
                            self.assertEqual(row.burst, first is not None and 4*first < i)

    def test_generated_one(self):
        p = Target(Program(("1", "", "", "")), 1)
        rows = list(trace(p, "1", 28))
        self.assertEqual(rows[0].appendant, "1000")
        self.assertEqual(rows[4].tape, "1000")
        self.assertEqual(rows[4].appendant, FLAG)
        self.assertFalse(any(r.burst for r in rows[:5]))
        self.assertTrue(all(r.burst for r in rows[5:]))
        self.assertEqual(rows[5].tape, "000"+FLAG)
        self.assertEqual(rows[8].tape, FLAG)
        self.assertEqual(rows[12].tape, FLAG*2)
        self.assertEqual(rows[20].tape, FLAG*4)

    def test_unmarked_live_tape(self):
        p = Target(Program(("1110", "")), 1)
        rows = list(trace(p, "0", 20))
        self.assertEqual(rows[-1].tape, "")
        never = Target(Program(("10", "")), 1)
        self.assertFalse(any(r.burst for r in trace(never, "10", 300)))
        self.assertTrue(any(r.burst for r in trace(never, "1", 5)))

    def test_rank_change(self):
        self.assertEqual(body(FLAG), 2484)
        for j in (0, 3, 12, 33, 257):
            for u in words(4):
                start = j+3*len(u)
                e = launch(j, u+FLAG)
                self.assertEqual(e-launch(j, u), 621 << (start+2))
                self.assertEqual(e-launch(j, u+"0"), 155 << (start+4))
                self.assertEqual(e-launch(j, u+"01"), 19 << (start+7))

    @skipUnless(EXE.is_file(), "the compact panel needs the native runner")
    def test_compact_panel(self):
        _, (_, before, after), data = lower()
        self.assertNotEqual(before, after)
        self.assertEqual([row[-1] for row in data], [0, 1, 1])
        _, rows = blink()
        self.assertEqual(rows, [("", 15, -25, 1), ("0000", 11, -25, 1),
                                ("1000", 9, -25, 1), (FLAG, 11, -25, 0)])
