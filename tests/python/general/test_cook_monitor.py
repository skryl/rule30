from itertools import product
from unittest import TestCase

from research.general.cook_monitor.cook_monitor import periodic_table, search
from research.general.orbits.orbits import sample
from research.watch_head.pilot.watch_head_pilot import BASE


def direct(step, period, t, q):
    seen = set()
    while q is not None:
        if (t % period, q) in seen:
            return False
        seen.add((t % period, q))
        q = step(t, q)
        t += 1
    return True


class MonitorTest(TestCase):
    def test_every_two_state_gate_filter(self):
        # The Bell board above ray zero returns after 26 ticks.
        _, rows = sample(BASE, [(t, t+9, 1) for t in range(52)], "python")
        self.assertEqual(rows[:26], rows[26:])
        self.assertEqual(set(rows), {"0", "1"})
        sizes = set()
        for table in product((None, 0, 1), repeat=4):
            def step(t, q):
                return table[2*q+int(rows[t % 26])]
            refs = periodic_table(2, 26, step)
            sizes.add(len(refs))
            self.assertLessEqual(len(refs), 2)
            for a, q in product(range(26), range(2)):
                want = direct(step, 26, a, q)
                trial = search(step, (a+26, q), refs)
                for _ in range(53):
                    _, got = next(trial)
                    if got is not None:
                        break
                self.assertEqual(want, got)
        self.assertEqual(sizes, {0, 1, 2})

    def test_unbounded_delay(self):
        # At powers of two leave state 1. An even exponent alarms,
        # an odd exponent goes permanently to 0. No fixed deadline.
        def step(t, q):
            if q and t and not t & (t-1):
                return None if t.bit_length() % 2 else 0
            return q
        for k in range(1, 15):
            t, verdict = list(search(step, (2**k+1, 1), [(0, 0)]))[-1]
            self.assertEqual(t, 2**(k+1)+1)
            self.assertEqual(verdict, (k+1) % 2 == 0)

    def test_alignment(self):
        def step(t, q):
            return (q+1) % 3
        refs = periodic_table(3, 1, step)
        self.assertEqual(refs, [(0, 0), (0, 1), (0, 2)])
        self.assertEqual(list(search(step, (3, 0), [(7, 1)]))[-1], (7, False))
        self.assertEqual(list(search(step, (100, 0), refs)), [(100, False)])
        with self.assertRaises(ValueError):
            list(search(lambda t, q: None, (3, 0), [(0, 0)]))
