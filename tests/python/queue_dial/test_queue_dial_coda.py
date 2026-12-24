import itertools
import unittest

from research.general.rule30.rule30 import Program
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.coda.queue_dial_coda import solve
from research.queue_dial.tint.queue_dial_tint import stream


def word(base, colors, through):
    """Independent packet placement by visiting every rank in turn."""
    packets = [None]*(through+1)
    i, d = 0, base
    while d <= through:
        for age in range(d, through+1, 2*d):
            packets[age] = (i % colors, age == d)
        i, d = i+1, 2*d
    return packets


def scan(packets, start, initial_state, step, alarm):
    state = initial_state
    for packet in packets[start:]:
        state = step(state, packet)
        if alarm(state):
            return True
    return False


class Coda(unittest.TestCase):
    def test_all_binary_readers_one_color(self):
        alphabet = {None: 0, (0, False): 1, (0, True): 2}
        for table in itertools.product(range(2), repeat=6):
            def step(q, packet):
                return table[3*q+alphabet[packet]]
            for mask in range(4):
                def alarm(q):
                    return mask & (1 << q)
                for base, start in [(1, 0), (3, 2), (2, 5), (1, 23)]:
                    r = solve(2, 0, step, alarm, base, 1, start)
                    packets = word(base, 1, base << r.rank)
                    self.assertEqual(r.fires, scan(packets, start, 0, step, alarm))
                    self.assertLessEqual(r.stages, 4**5)

    def test_every_offset_in_three_colors(self):
        for base in [1, 2, 3, 7]:
            for start in range(90):
                def step(q, packet):
                    if packet is None:
                        return (q+1) % 3
                    c, new = packet
                    return 3 if new and c == q else (q+2*c) % 3

                r = solve(4, 2, step, lambda q: q == 3, base, 3, start)
                packets = word(base, 3, base << r.rank)
                self.assertEqual(r.fires, scan(packets, start, 2, step, lambda q: q == 3))

    def test_large_start(self):
        for power in (1024, 1025):
            start = (1 << power)+1
            r = solve(2, 0, lambda q, p: int(p == (1, True)), bool, 1, 3, start)
            self.assertTrue(r.fires)
            self.assertEqual(r.rank, 1027)

    def test_absent_packet(self):
        r = solve(2, 0, lambda q, p: int(p == (3, False)), bool, base=128)
        self.assertFalse(r.fires)

    def test_physical_stream(self):
        row = initial(Program(("0",)), "1")
        packets, _ = stream(row, 1024, 17)
        base = 1 << (len(row.data)-1)
        for packet in [(0, True), (2, False), (1, True), (0, False)]:
            r = solve(2, 0, lambda q, p: int(p == packet), bool, base, 3, base+1)
            self.assertTrue(r.fires)
            self.assertLessEqual(base << r.rank, 1024)
            self.assertIn(packet, packets[base+1:(base << r.rank)+1])
