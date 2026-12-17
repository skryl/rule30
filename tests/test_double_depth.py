from itertools import product
from unittest import TestCase

from research.double.counter.double_counter import State
from research.double.depth.double_depth import (HEADER, PERIOD, decode, evolve, install, panel, probe, sense,
                          snapshot, station, trial, weigh)
from research.double.port.double_port import sweep
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class DoubleDepthTest(TestCase):
    limit = 1 << 24

    def test_ordinary_evolution(self):
        # The packed implementation keeps the entire blank-tail patch.
        for s in (State(0, 0, 0), State(0, 4, 4), State(0, 0, 0, 0)):
            word = install(s, limit=self.limit)
            actual = evolve(word)
            row = list(Row(word).cone(-64, len(word)+63, 64))[-1]
            self.assertEqual(actual, "".join(map(str, row)))
            self.assertEqual(decode(actual, limit=self.limit), s.advance())

    def test_signed(self):
        for s in (State(0, 4, 4), State(15, -8, -3), State(0, 0, 0, 0)):
            word = install(s, limit=self.limit)
            self.assertEqual(decode(word, limit=self.limit), s)
            curr = evolve(word, 64*80)
            for padding in (0, 9287):
                self.assertEqual(decode("0"*padding + curr, limit=self.limit), s.at(80))

    def test_joint_zero_and_aliases(self):
        s = State(0, 0, 1)
        word = install(s, limit=self.limit)
        for n, alarm in ((0, 1), (1, 3), (2, 2), (4, 0), (65, 0), (257, 0)):
            curr = evolve(word, 64*n)
            got = decode(curr, limit=self.limit)
            self.assertEqual(got, s.at(n))
            self.assertEqual(got.tag(), alarm)
            if n % 64 == 1:
                self.assertEqual(curr[-HEADER:], evolve(word)[-HEADER:])

    def test_signed_windows(self):
        # Suffixes much shorter than the current word suffice for residues
        # and for exact tests whose block drifts cancel.
        for s in (State(0, 0, 0), State(0, 4, 4), State(15, -8, -3), State(0, 0, 0, 0)):
            curr = evolve(install(s, limit=self.limit), 64*257)
            now = s.at(257)
            self.assertGreater(len(curr), 32000)
            self.assertIsNone(probe(curr[-30:], 4, limit=self.limit))
            self.assertIsNone(weigh(curr[-30:], limit=self.limit))
            self.assertEqual(probe(curr[-64:], 6, limit=self.limit), now.residue(6))
            self.assertEqual(weigh(curr[-64:], limit=self.limit), 8*now.b - 15*now.c)

    def test_witnesses(self):
        # Both amounts return modulo four after 64 commands, but a deeper
        # suffix certifies nonzero. A missing carry must not be read as 0.
        curr = evolve(install(State(0, 0, 0), limit=self.limit), PERIOD)
        self.assertEqual(probe(curr[-35:], 0), State(0, 0, 0))
        self.assertIsNone(probe(curr[-35:], 6))
        self.assertEqual(probe(curr[-64:], 6), State(0, 196, 224))
        self.assertEqual(weigh(curr[-35:]), 0)
        with self.assertRaises(ValueError):
            weigh(curr[-35:], 1, -1)

    def test_sticky_observer(self):
        for s in (State(0, 0, 1), State(0, 32, 0), State(0, 0, 0, 0)):
            word = install(s, limit=self.limit).rjust(64, "0")
            stopped = False
            for n in range(140):
                window = word[-64:]
                tag, stopped = trial(window, stopped, limit=self.limit)
                self.assertEqual(tag, s.at(n).tag())
                self.assertEqual(stopped, max(s.at(n).b, s.at(n).c) < 0)
                word = evolve(window)

    def test_physical_timer(self):
        # The right continuation beyond the timer interval is arbitrary.
        for d in (0, 1, 2, 5):
            row = Row("0"*(4*d)+"111101001", 1-2*d, "10", "011")
            bits = [u[0] for u in row.cone(0, 0, 4*d+20)]
            self.assertEqual(bits, [0]*(2*d)+[1]*(2*d+21))

    def test_timer_collision(self):
        for g, p, q in product(range(2), repeat=3):
            for d in (1, 2, 9):
                row = Row(str(g)+"0"*(4*d)+str(p)+str(q), -2*d, "01110", "111001")
                cells = list(row.cone(0, 2, 2*d+1))
                self.assertEqual(cells[-2], (g, p, p | q))
                self.assertEqual(cells[-1][1], g ^ (p | q))

    def test_station_panel(self):
        # Starting 63 commands after alignment puts the gate at tick 54
        # and the first alias at tick 64. All inputs preserve both reads.
        s = State(0, 0, 1).at(63)
        for g, p, q in product(range(2), repeat=3):
            row = panel(s, g, p, q, limit=self.limit)
            cells = list(row.cone(0, 2, 64))
            self.assertEqual(cells[54], (g, p, p | q))
            self.assertEqual(cells[55][1], g ^ (p | q))
            self.assertEqual(cells[0][0], 0)
            self.assertEqual(cells[64][0], 1)
            self.assertEqual(sense(row.data[-64:], cells[0][0]), s.tag())
            self.assertEqual(sense(evolve(row.data[-64:])[-64:], cells[64][0]), 0)

    def test_station(self):
        # Both windows are read on the very same unedited orbit.
        for s in (State(0, 0, 1), State(0, 32, 0), State(15, -8, -3)):
            row = station(s, limit=self.limit)
            p = row.start+len(row.data)-1
            d = (1-row.start)//64
            times = (0, 1, 2, 35, d-1, d, d+1)
            windows = [u for n in times for u in ((64*n, 0, 1), (64*n, p+64*n-63, 64))]
            _, raw = sample(row, windows)
            for n, a, w in zip(times, raw[::2], raw[1::2]):
                self.assertEqual(int(a), int(n >= d))
                self.assertEqual(sense(w, int(a), limit=self.limit), s.at(n).tag())
                if n < d:
                    self.assertEqual(snapshot(w, limit=self.limit), s.at(n))
                if n == 65 and s == State(0, 0, 1):
                    self.assertEqual(snapshot(w).tag(), 3)
                    self.assertEqual(sense(w, int(a)), 0)

    def test_record_from_direct_periods(self):
        # A separate slow construction by testing each whole period.
        s = State(0, 0, 0)
        x = s.port(wide=True)
        p = PERIOD
        for bit in (0, 0, 0, 1):
            while sweep(2*x, p) != 2*x:
                self.assertEqual(sweep(2*x, p), 2*x+1)
                x *= 2
                p *= 2
            x = 2*x + bit
        self.assertEqual(install(s, limit=self.limit), f"{x:b}"[::-1])

    def test_modular(self):
        # Small temporal periods for five independent mask examples.
        for k, c, m in ((0, 3, 26804), (1, 6, 12413), (2, 9, 50088),
                        (3, 24, 36607), (4, 52, 10555)):
            s = State(0, 0, c, m).at(17)
            word = install(s, k, limit=self.limit)
            self.assertEqual(decode(word, k, limit=self.limit), s.residue(k))
            n = (64 << k) + 3
            curr = evolve(word, 64*n)
            self.assertEqual(decode(curr, k, limit=self.limit), s.at(n).residue(k))

    def test_precision_independent_seed(self):
        s = State(0, 0, 3, 26804)
        word = install(s, 0, limit=self.limit)
        n = 407
        curr = evolve(word, 64*n)
        for k in range(6):
            self.assertEqual(decode(curr, k, limit=self.limit), s.at(n).residue(k))

    def test_untouched_payload(self):
        s = State(11, -123456, 987653, 26804)
        k = 0
        size = HEADER + 3*(19+k) + (8192 << k)
        word = install(s, k, limit=self.limit)
        word = "101011" + word.rjust(size, "0")
        curr = evolve(word, 64*69)
        self.assertEqual(decode(curr[-size:], k, limit=self.limit), s.at(69).residue(k))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            decode("10")
        with self.assertRaises(ValueError):
            install(State(0, 0, 0), -1)
        with self.assertRaises(OverflowError):
            install(State(0, 0, 0), limit=PERIOD)
