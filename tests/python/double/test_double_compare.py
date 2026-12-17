from itertools import product
from unittest import TestCase

from research.double.compare.double_compare import pulse, scaled, timed
from research.double.counter.double_counter import State, install, restore
from research.double.port.double_port import BASE, code
from research.general.orbits.orbits import sample


class DoubleCompareTest(TestCase):
    def test_signed_dates(self):
        # Sweep both sides of the 32-step division, including coincident dates.
        for i, delta in product((-10**60, -33, -1, 0, 1, 32, 10**60), range(-64, 65)):
            j = i+delta
            s = timed(i, j)
            self.assertEqual(s.events(), {t: (t == i) + 2*(t == j) for t in (i, j)})
            self.assertEqual(restore(s.a, i, j), s)

    def test_masks(self):
        # Check the transition into a first joint zero, and the one leaving it.
        excluded = []
        for mask in range(65536):
            self.assertEqual(State(0, 0, 0, mask).advance().tag() == 3, mask & 1 == 0)
            try:
                s = scaled(0, 0, mask)
            except ValueError:
                excluded.append(mask)
                for a in range(16):
                    self.assertNotEqual(State(a, 0, 0, mask).at(-1).tag(), 0)
            else:
                self.assertEqual(State(s.a+1, 1, 1, mask).advance(), s)
        self.assertEqual(excluded, [0xfffe, 0xffff])

    def test_intervals_and_recovery(self):
        masks = (0, 1, BASE, 0x5555, 0xaaaa, 0x7fff, 0xfffe, 0xffff)
        for mask, i, j in product(masks, (-1, 0, 1), (-1, 0, 1)):
            s = pulse(i, j, mask)
            hits = s.events()
            self.assertEqual([k for k, v in hits.items() if v == 3], [32*i] if i == j else [])
            self.assertEqual([k for k, v in hits.items() if v & 1], [32*i])
            self.assertTrue(hits[32*j] & 2)
            for k, v in hits.items():
                if v & 2:
                    self.assertLessEqual(abs(k-32*j), 16)
                    self.assertEqual(restore(s.a, 32*i, k, mask), s)
            if mask < 0xfffe:
                x = scaled(i, j, mask)
                first = 32*min(i, j)
                self.assertEqual(min(x.events()), first)
                self.assertEqual(x.at(first).tag(), (i <= j) + 2*(j <= i))

    def test_sharp_bounds(self):
        expected = {t: 2 for t in range(5)}
        expected.update({19: 1, 20: 1})
        self.assertEqual(State(3, 18, 0).events(), expected)
        expected = {t: 2 for t in range(17)}
        expected[-1] = 1  # B already reached zero on the previous command.
        expected[0] = 3
        self.assertEqual(State(15, 0, 0, 0x5555).events(), expected)

    def test_stationary_words(self):
        # Read every tick of the actual Rule 30 cone, including the next gate.
        for i, j in ((0, 0), (0, 1), (1, 0), (3, 3), (7, 2), (2, 7), (-2, 3)):
            x = install(timed(i, j))
            _, words = sample(x, [(t, 0, 11) for t in range(64*max(i, j)+67)], "python")
            seen = {}
            for t, word in enumerate(words):
                if word[:9] == "111001010":
                    seen[t] = (word[9] == "0") + 2*(word[10] == "0")
                    self.assertEqual(words[t+1][9] == "0", i == j)
            self.assertEqual(seen, {64*t: (t == i) + 2*(t == j)
                                    for t in (i, j) if t >= 0})

    def test_scaled_gate(self):
        for mask, i, j in ((0, 1, 2), (0x7fff, 2, 1), (BASE, 1, 1)):
            state = scaled(i, j, mask)
            _, words = sample(install(state), [(t, 0, 11) for t in range(2050)], "python")
            self.assertFalse(any(w.startswith("111001010") for w in words[:2048]))
            self.assertEqual(words[2048], "111001010"+str(int(i > j))+str(int(j > i)))
            self.assertEqual(words[2049][9] == "0", i == j)

    def test_controller_limit(self):
        for mask in (0, BASE, 0x5555, 0xffff):
            a, b = pulse(0, 0, mask), pulse(1, 0, mask)
            self.assertEqual(min(a.events()), min(b.events()))
            self.assertEqual(code(a.a, a.b, a.c, mask), code(b.a, b.b, b.c, mask))
            for s, value in ((a, "0"), (b, "1")):
                _, (wire,) = sample(install(s), [(1, 9, 1)], "python")
                self.assertEqual(wire, value)
