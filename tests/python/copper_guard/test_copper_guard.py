from itertools import product
from unittest import TestCase, skipUnless

from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import launch
from research.copper_guard.overview.copper_guard import FLAG, PACKETS, comma_free, encode, replay, target, triples
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, Row, words


class TestCopperGuard(TestCase):
    def test_comma_free(self):
        self.assertTrue(comma_free(PACKETS))
        self.assertEqual([len(list(triples(n))) for n in range(1, 5)], [0, 0, 0, 28])
        # Two reserved control positions, a common guard, last-position data.
        self.assertEqual([w for w in triples(4)
                          if w[0][:3] == w[1][:3] and w[0].startswith("00")
                          and w[2].startswith("11") and w[2].endswith("0")], [PACKETS])
        for group in product(PACKETS, repeat=4):
            word = "".join(group)
            for n in range(len(word)):
                self.assertEqual(word[n:n+4] in PACKETS, n % 4 == 0)

    def test_phase_and_onset(self):
        for m in range(1, 4):
            for rules in product(words(1), repeat=m):
                for mark in range(m):
                    p = Target(Program(rules), mark)
                    q = target(p)
                    self.assertEqual(q.mark, 4*p.mark+3)
                    for word in words(2):
                        original = list(p.program.states(word, 16))
                        onset = next((4*i+4 for i, (k, w) in enumerate(original)
                                      if k == mark and w.startswith("1")), None)
                        for i, (k, w) in enumerate(q.program.states(encode(word), 64)):
                            alarm = onset is not None and i >= onset
                            self.assertEqual(FLAG in w, alarm)
                            if not alarm and i % 4 == 0:
                                phase, raw = original[i//4]
                                self.assertEqual((k, w), (4*phase, encode(raw)))

    def test_generated_and_copied(self):
        q = target(Target(Program(("1", "")), 1))
        rows = list(q.program.states(encode("1"), 20))
        self.assertEqual([rows[i][1] for i in (0, 4, 7, 8, 12, 20)],
                         ["0011", "0011", "1", FLAG, FLAG*2, FLAG*4])

    def test_rank(self):
        for j in (0, 3, 48, 257):
            for survivor in words(4):
                k = j+3*len(survivor)
                d = (2 << k)-launch(j, survivor)
                self.assertGreater(d, 0)
                self.assertLess(d, 2 << k)
                for v in [FLAG, *map(encode, words(3))]:
                    age = launch(j, survivor+v)
                    self.assertEqual((-age) % (2 << k), d)
                    contact = age+d
                    self.assertEqual(contact & -contact, (8 if v == FLAG else 2) << k)

    @skipUnless(EXE.is_file(), "requires orbit_fast")
    def test_physical(self):
        _, column, rows = replay()
        self.assertEqual(column, 24)
        self.assertEqual([r.start for r in rows], [33, 79009, 111777, 79585])
        self.assertEqual([r.pair for r in rows], ["11", "11", "11", "01"])
        self.assertEqual(len(set(r.history[:-1] for r in rows)), 1)
        for r in rows:
            self.assertEqual(len(r.history), 40)
            self.assertEqual(r.history[-1] == "1", r.word == FLAG)
            # Independent scalar replay from a clipped cone.
            self.assertEqual(r.history, "".join(str(x) for x, in Row(r.strip).cone(39, 39, 39)))
            # Each flip starts a separate diagnostic run at tick t.
            strip = tuple(map(int, r.strip))
            for t in range(40):
                edited = (1-strip[0], *strip[1:])
                for _ in range(39-t):
                    edited = step(edited)
                self.assertEqual(edited, (int(r.word != FLAG),))
                strip = step(strip)


def step(x):
    return tuple(a ^ (b | c) for a, b, c in zip(x, x[1:], x[2:]))
