"""Small unedited Rule 30 cones for the two TrackFlag startup protocols.

The constants in the universal interpreter are much too large to replay.
These exercises instantiate the general marker and stationary-window
lemmas at small exponents, with independent reference checks.
"""
import itertools
import unittest

from research.general.rule30.rule30 import Row


def upper(word, ticks):
    # Least significant bit is the leftmost initial coordinate. The
    # moving row at time t contains the cells at absolute sites t+i.
    bits = int(word[::-1] or '0', 2)
    for _ in range(ticks + 1):
        yield bits
        bits ^= (bits >> 1) | (bits >> 2)


def layer(t, q=0):
    return max(0, (t // (2*q+1)).bit_length()-1)


def mask_site(t, q):
    return t + 8*((2*q+1) << layer(t, q))


def packet(length, data):
    return '0'*(8*length) + '1' + '0'*(4*length) + data + '1'


def weave(bits):
    return ''.join('01000000' if c else '10000000' for c in bits)


def scanner(bits, count):
    # The proof uses a fixed program-dependent offset and 24 bits
    # between trials. Four bits suffice here to separate small windows.
    def start(j):
        return 2 << (4*j)

    length = len(bits)
    w = weave(bits) + '01' + '10'*(5*start(length)+2) + '1'
    state, pulses = 0, []
    end = 5*start(count)+1
    for t, x in enumerate(upper(w, end)):
        j = max(0, (t.bit_length()-2)//4)
        begin = start(j)
        last = 5*begin+1
        if begin <= t <= last:
            site = 2+8*j+5*begin
            hit = x >> (site-t) & 1
            if t == last:
                state &= 1-hit
                if state:
                    pulses.append((j, t))
            else:
                state = hit if t == begin else state & hit
    return pulses


class TrackFlagStart(unittest.TestCase):
    def test_moving_frame(self):
        w = '111010000001011' * 7
        x = Row(w)
        for t, row in enumerate(upper(w, 15)):
            ref = tuple(x.cone(t, t+19, t))[-1]
            self.assertEqual(ref, tuple(row >> i & 1 for i in range(20)))

    def test_single_physical_bit(self):
        for q, level in itertools.product(range(4), range(2, 6)):
            size = (2*q+1) << level
            data = ('101101' * size)[:size-1]
            signal = [t for t, y in enumerate(upper(packet(size, data), 3*size))
                      if y >> (mask_site(t, q)-t) & 1]
            self.assertEqual(signal, list(range(size, 2*size)))

    def test_stationary_window(self):
        for t in (2, 4, 8):
            x = Row('1'+'10'*(5*t+2)+'1', -1)
            trace = [bit for bit, in x.cone(5*t, 5*t, 5*t+1)]
            self.assertEqual(trace[t:], [1]*(4*t+1)+[0])

    def test_stationary_scan(self):
        for n in range(3):
            for bits in itertools.product(range(2), repeat=n):
                self.assertEqual(scanner(bits, 2), [(n, 5*(2 << (4*n))+1)])


if __name__ == '__main__':
    unittest.main()
