"""Period growth and simultaneous observation on both light fronts."""

from itertools import product
from unittest import TestCase

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def ring_period(bits, west):
    """Time recurrence of the untouched exterior in its moving frame."""
    old = tuple(map(int, bits))
    seen = {}
    while old not in seen:
        seen[old] = len(seen)
        u = old * 3
        if west:
            old = tuple(u[j+2] ^ (u[j+1] | u[j]) for j in range(len(old)))
        else:
            old = tuple(u[j] ^ (u[j+1] | u[j+2]) for j in range(len(old)))
    return seen[old], len(seen)-seen[old]


class EdgesTest(TestCase):
    def test_sharp(self):
        row = Row('110010001')
        _, traces = sample(row, [(t, -t, 9) for t in range(64)])
        for t in range(60):
            self.assertEqual(traces[t][:3], traces[t+1][:3])
            self.assertEqual(traces[t][:8], traces[t+2][:8])
            self.assertNotEqual(traces[t][8], traces[t+2][8])
            self.assertEqual(traces[t], traces[t+4])

    def test_all_small_blocks(self):
        # Each right extension has five freely chosen bits. The periodic
        # part immediately to its west supplies two inputs on every step.
        for q in range(1, 5):
            for left in product(range(2), repeat=q):
                s, p = ring_period(left, True)
                for data in product(range(2), repeat=5):
                    expected = s+5*p+2
                    through = expected+2*p
                    # Forward application of Rule 30 to the complete initial cone.
                    raw = [left[j % q] for j in range(2*through+q-1, -1, -1)]
                    raw.extend(data)
                    for t in range(through):
                        if t == expected:
                            saved = raw[-(q+5):]
                        raw = [a ^ (b | c) for a, b, c in zip(raw, raw[1:], raw[2:])]
                    self.assertEqual(raw, saved)

    def test_joint_observation(self):
        k, d = 2, 3
        for left, right in [('0', '0'), ('101', '01'), ('10010', '011')]:
            row = Row('0100110101110100', 1, left=left, right=right)
            s, p = ring_period(left, True)
            u, f = ring_period(right, False)
            start = s+5*p*(2**k-1)+2*k+u
            period = p*f*2**max(k, d)
            self.assertLessEqual(start+period, 8*2**(len(left)+len(right)+max(k, d))+2*k)
            windows = []
            for t in range(start+period+32):
                windows.append((t, 1-len(left)-t, len(left)+5*k))
                windows.append((t, 1+len(row.data)-d+t, len(right)+d))
            _, raw = sample(row, windows)
            for i in range(2*start, 2*(start+32)):
                self.assertEqual(raw[i], raw[i+2*period])
