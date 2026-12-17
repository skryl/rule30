from collections import deque
from itertools import product
from unittest import TestCase

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.counter.forward_loom_bobbin_counter import follow, seed
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send
from research.forward_loom_bobbin.switch.forward_loom_bobbin_switch import PACKETS, install, replay
from research.general.rule30.rule30 import words


class TestSwitch(TestCase):
    def test_packets_restore_every_cursor(self):
        for side, digit, operand in product((0, 1), (2, 3), (0, 1)):
            code = PACKETS[side][digit-2]
            self.assertLessEqual(len(code), 87)
            self.assertLessEqual(set(code), set("012"))
            residual = tuple(map(int, code))
            for cursor in (1, 0, 2-operand, 2-operand, 2, 2, 2):
                write, residual = send(cursor, residual)
                self.assertEqual(write, cursor)
            self.assertEqual(residual, (digit,) if side == operand else ())

    def test_unequal_targets(self):
        for n, b, x in product((0, 1, 2, 5), (0, 1), words(3)):
            y = "11000"+x+"0"
            trace = replay(n, x, y, b)
            target = (x, y)[b ^ (n % 2)]
            q = deque(target)
            for k in range(len(q)):
                if q.popleft() == "1":
                    q.extend(TABLE[k % 5])
            self.assertEqual((trace.tick % 5, trace.queue), (len(target) % 5, "".join(q)))
            a = len(scan(0, x).ones)+len(scan(0, y).ones)
            bound = 10*(70*(n//2)**3+5)+35+5*87*(5*a+8)
            self.assertLessEqual(len(install(n, x, y, b)), bound)

    def test_generated_slot(self):
        for n in (0, 1, 4, 7):
            x, y = "1011", "001"
            t0, t1 = (replay(n, x, y, bit) for bit in (0, 1))
            self.assertEqual([r[:2] for r in t0.rows], [r[:2] for r in t1.rows])
            a, b = (install(n, x, y, bit) for bit in (0, 1))
            j = t0.rows[0].command
            self.assertEqual(len(a), len(b))
            self.assertEqual([i for i, p in enumerate(zip(a, b)) if p[0] != p[1]], [j-1, j])
            for m in range(n+1):
                self.assertEqual(t0.rows[m].command % 5, 2)
                self.assertEqual(t0.rows[m].bit, m % 2)
                trial = replay(n, x, y, 0, (m, 1-m % 2))
                self.assertEqual(trial.rows[:m], t0.rows[:m])
                self.assertEqual(trial.rows[m:], t1.rows[m:])
                self.assertEqual(trial[1:], t1[1:])

    def test_halt_or_permanent_counter(self):
        counter = seed("11")
        stop, go = (replay(1, counter, "", bit) for bit in (0, 1))
        self.assertEqual(stop[1:], (16967850, ""))
        self.assertEqual(go.tick, 16694514)
        self.assertEqual(go.rows[1], (3497490, 6994907, 0))
        self.assertEqual(stop.rows[1], (3497490, 6994907, 1))
        q, t = deque(go.queue), go.tick
        for k, value in enumerate(("11", "00", "01", "10")):
            t, observed = follow(q, t, 1, (k+1) % 4)
            self.assertEqual(observed.pairs, value)
        self.assertEqual(t-go.tick, 81690)
        self.assertEqual("".join(q), go.queue)

    def test_invalid(self):
        for args in ((-1, "", "", 0), (0, "", "", 2), (1, "2", "", 1), (1, "", "a", 1),
                     (1, "", "", 0, (2, 0)), (1, "", "", 0, (1, -1))):
            with self.assertRaises(ValueError):
                replay(*args)
