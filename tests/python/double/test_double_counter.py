from itertools import product
from unittest import TestCase

from research.double.counter.double_counter import (BASE, CLOCK, MARKER, State, decode, edit_flags, install,
                            read_flags, read_mask, replay, restore, terminal, whole_step)
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


class DoubleCounterTest(TestCase):
    def test_signed_jumps(self):
        for a, mask in product(range(16), (0, BASE, 0x5555, 0xffff)):
            s = State(a, 13-a, -a, mask)
            self.assertEqual(s.at(-1).advance(), s)
            self.assertEqual(s.at(32), State(a, s.b-30, s.c-16, mask))
            for i in (-10**40, -33, -1, 0, 1, 31, 10**40):
                self.assertEqual(s.at(i).at(-i), s)
                self.assertEqual(s.at(i+1), s.at(i).advance())

    def test_all_dates(self):
        # No state can skip zero. Count consecutive zeros as separate reports.
        for a, b, c in product(range(16), range(-2, 3), range(-2, 3)):
            s = State(a, b, c)
            u = s.at(-32)
            expected = {}
            for i in range(-32, 32):
                if u.tag():
                    expected[i] = u.tag()
                u = u.advance()
            self.assertEqual(s.events(), expected)
            for bit in (1, 2):
                self.assertTrue(any(t & bit for t in expected.values()))
        s = restore(9, -10**80, 10**75, 0x2222)
        self.assertEqual(s.events()[-10**80], 1)
        self.assertEqual(s.events()[10**75], 2)

    def test_lean_terminal_words(self):
        # #eval (stored Mask.base).terminal Mask.base ⟨0,0,0⟩ and guarded.terminal.
        s = State(0, 0, 0)
        self.assertEqual(int(terminal(s).data[::-1], 2),
                         0x804edad7033387696532eb363697819231623e92f688be7385569df7c7d3d5c75d7c2cd54a7)
        self.assertEqual(int(terminal(s, guarded=True).data[::-1], 2),
                         0x804edad5fa8b89b68481e8aa7bc45117c725beab4a7)
        self.assertEqual(s.binary(), "101001110010011000001010000")

    def test_stored_or_guarded(self):
        examples = (State(2, 1, 0), State(0, 0, 0, 0), State(4, -3, -1, 0xaaaa),
                    State(10, 6, -4, 1), State(7, -2, 3, 0xffff), State(6, 5, 2, 0xfffe))
        for s, g in product(examples, (False, True)):
            x = install(s, guarded=g)
            self.assertEqual((x.left, x.right), (CLOCK.left, "0"))
            self.assertEqual(len(x.left), 155)
            self.assertEqual(x.start+len(x.data), s.position(g)+28)
            self.assertEqual(int(x.data[-28:][::-1], 2), s.port())
            self.assertEqual(decode(x, guarded_mask=s.mask if g else None), s)
            self.assertTrue(whole_step(s, guarded=g))
            first = min(s.events())-3
            launches = replay(s.at(first), max(s.events())-first+5, guarded=g)
            self.assertEqual(launches.reports, {64*(k-first): v for k, v in s.events().items()})

    def test_reference_backend(self):
        for g in (False, True):
            for s in (State(2, 0, 0), State(6, -2, -2), State(5, 0, 1, 0x2641)):
                x = install(s, guarded=g)
                self.assertEqual(install(s, "python", guarded=g), x)
                self.assertEqual(decode(x, "python", guarded_mask=s.mask if g else None), s)
                self.assertEqual(replay(s, 3, "python", guarded=g), replay(s, 3, guarded=g))

    def test_single_site_and_pair(self):
        s = State(0, 0, 0, 0)
        row = install(s.at(-1))
        _, observed = sample(row, [(k, 0, 11) for k in range(258)])
        self.assertEqual([k for k, w in enumerate(observed) if w.startswith(MARKER)], [64, 128, 192])
        trace = "".join(w[0] for w in observed)
        self.assertEqual([i for i in range(7, len(trace)) if trace[i-7:i+1] == "11101001"],
                         [64, 128])
        self.assertEqual([read_flags(observed[k]) for k in (64, 128, 192)], [3, 3, 2])
        self.assertEqual(edit_flags(row, 64), (0, 1, 1))
        self.assertEqual(edit_flags(row, 192), (1, 0, 1))
        self.assertEqual(edit_flags(install(State(3, 0, 1)), 0), (1, 1, 0))

    def test_retained_mask(self):
        for s in (State(7, -5, 12, 0x1234), State(4, 9, 11, 0xabcd), State(8, -50, -21, 1)):
            row = install(s)
            r = row.start+len(row.data)-1
            for n in (0, 1, 3, 33):
                t = 64*n
                _, (high,) = sample(row, [(t, r+t-155, 156)])
                self.assertEqual(read_mask(Row(high, r+t-155, left="101")), s.mask)

    def test_stationary_gate_and_controller_are_distinct(self):
        x, y = (install(State(2, b, 0)) for b in (0, 30))
        for t in (0, 64, 8192):
            self.assertEqual(sample(x, [(t, 208+t, 28)])[1], sample(y, [(t, 208+t, 28)])[1])
        self.assertNotEqual(cone(x, 0, 11), cone(y, 0, 11))
        self.assertEqual((sample(x, [(1, 9, 1)])[1], sample(y, [(1, 9, 1)])[1]),
                         (["0"], ["1"]))

    def test_invalid(self):
        for a, mask in ((-1, 1), (16, 1), (0, -1), (0, 65536)):
            with self.assertRaises(ValueError):
                State(a, 0, 0, mask)
        with self.assertRaises(ValueError):
            replay(State(0, 0, 0), -1)
        with self.assertRaises(ValueError):
            read_flags(MARKER+"11")
        with self.assertRaises(ValueError):
            edit_flags(install(State(1, 1, 1)), 0)
        with self.assertRaises(ValueError):
            decode(Row("1", right="1"))
