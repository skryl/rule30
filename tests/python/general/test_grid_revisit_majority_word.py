import os
import unittest

from research.general.grid_revisit import grid_revisit_majority_word as tape
from research.general.lamp_stop.borrow_script import Op, Sub


class WordTests(unittest.TestCase):
    def test_exact_events(self):
        for params, bits, b in (({}, "0", 0), ({}, "1", 1),
                                (dict(program="AS"), "11", 0),
                                (dict(program="AS"), "10", 1)):
            for r in range(4):
                for word in ("", "0", "1", "0010101", "1011001", "0"*69+"10"):
                    t = tape.replay(bits, word, r=r, **params)
                    self.assertEqual(t.digits, word)
                    self.assertEqual(t.states, str(int(b or "1" in word)))
                    self.assertEqual(t.begin, 2*r+2)
                    events = tuple(t.begin+2*i for i, c in enumerate(word) if c == "1")
                    self.assertEqual(t.failures, ((0,) if b else ())+events)
                    if events and not b:
                        k = 4*r+4*word.index("1")+3
                        self.assertEqual(t.trajectory[events[0]+1], "10")
                        self.assertEqual(t.memory.index("1"), k)

    def test_each_direction(self):
        jobs = (Op(6, 1), Sub("0"*17), Op(6, 1))
        for word in ("00000", "00100", "10101"):
            for f in range(len(word)):
                y = tape.replay("11", word, jobs, program="AS", flip=f)
                d = word[:f]+str(1-int(word[f]))+word[f+1:]
                self.assertEqual(y.states, "1001" if "1" in d else "0110")

    def test_independence(self):
        for w in ("00101", "11111100", ""):
            for program in ("AS", None):
                b = tape.install(w, (), 4, (1, 1, 1), program, False)
                row = b.row(0)
                for j, p in enumerate(b.pins):
                    y = b.row(1 << j)
                    self.assertEqual([i+row.start for i, (x, z) in
                                      enumerate(zip(row.data, y.data)) if x != z], [p])

    def test_initial_front(self):
        for program in ("AS", None):
            for first in ("", "01", "111", "00000"):
                x = tape.install(first+"0110", (), 1, (1,), program, False)
                y = tape.install(first+"1001", (), 1, (1,), program, False)
                for control in (0, 1):
                    u, v = x.row(control), y.row(control)
                    pos = max(i+u.start for i, (a, b) in
                              enumerate(zip(u.data, v.data)) if a != b)
                    self.assertEqual(pos, tape.sites(x, len(first)+4)[len(first)])

    def test_loading(self):
        for program in ("AS", None):
            n = 8
            base = tape.read(tape.install("0"*n, (), 3, (1,), program, False), n)
            for raw in (base, "01101011", base[:5]+str(1-int(base[5]))+"11"):
                w = tape.encode(raw, r=3, program=program)
                x = tape.install(w, (), 3, (1,), program, False)
                self.assertEqual(len(w), n)
                for control in (0, 1):
                    self.assertEqual(tape.read(x, n, control), raw)
                y = tape.replay("11" if program else "0", w, r=3, program=program)
                if raw == base:
                    self.assertEqual(w, "0"*n)
                    self.assertFalse(y.failures)
                else:
                    j = next(k for k in range(n) if base[k] != raw[k])
                    self.assertEqual(y.failures[0], y.begin+2*j)
                self.assertEqual(y.states, str(int(raw != base)))

    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_DOCK") and tape.EXE.is_file(),
                         "requires the native runner and RULE30_SHIFT_DOCK")
    def test_stationary(self):
        for s, w, f, expect in (("11", "00100", None, True), ("11", "00100", 2, False),
                                ("11", "00101", 2, True), ("11", "00000", None, False),
                                ("10", "00000", None, True)):
            z = tape.replay(s, w, program="AS", flip=f, alarm=True, scan=True)
            self.assertEqual(z.first is not None, expect)
            self.assertEqual(z.alarms, (z.first,) if expect else ())


if __name__ == "__main__":
    unittest.main()
