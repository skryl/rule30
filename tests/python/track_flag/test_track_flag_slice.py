"""Cold suffix tests on reduced physical windows and ordinary samples."""

import unittest

from research.compass_queue.overview.compass_queue import encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_flag.cluster.track_flag_cluster import address, logs, query
from research.track_flag.slate.track_flag_slate import log2
from research.track_flag.slate.track_flag_slate_replay import block, square, window
from research.track_flag.slice.track_flag_slice import answer, test as read_bits
from research.track_pair_read.overview.track_pair_read_serial import panel


def splice(program, start, slots):
    """Omit coasts and compress blank bands after the marker settles."""
    board = panel(program)
    bits = []
    for i in slots:
        head, count, tail = window(board, start+i)
        bits.extend(head+(0,)*min(count, 36+count % 2)+tail)
    return bits


class SliceTest(unittest.TestCase):
    def test_last_report_only(self):
        p = Program(("000",))
        bits = splice(p, square(p, "1", 4), range(256))
        self.assertTrue(read_bits(p, bits))
        self.assertFalse(read_bits(p, bits[:-1]))
        self.assertFalse(read_bits(p, bits+[0]))
        self.assertFalse(read_bits(p, []))

        # A synthetic clock with exactly this many bits in the suffix.
        # The stream only models a matched group at relative times.
        t = 1 << len(bits)
        start = t+1-len(bits)
        self.assertTrue(answer(p, 0, t, lambda i: bits[i-start], r=start))
        self.assertFalse(answer(p, 0, t, self.fail, r=start+1))

    def test_arbitrary_truncation_is_unsafe(self):
        p = Program(("001",))
        self.assertEqual([w for _, w in p.states("1", 3)], ["1", "001", "01", "1"])
        start = block(["1", "", "", ""])
        early = splice(p, start, range(9))
        late = splice(p, start, range(9, 25))
        self.assertTrue(read_bits(p, late))
        self.assertFalse(read_bits(p, early+late))

    def test_exact_observation_interval(self):
        p = Program(("001",))
        for m in range(5):
            for r in (0, 1, 2, 7, 8, 23, 64, 255, 256, 997, 1 << 1024):
                h = r+logs(m+1, r)
                for t in (max(0, h-1), h, h+1, 2*h+1, h*h):
                    found = []

                    def observe(i):
                        self.assertGreaterEqual(i, r)
                        found.append(i)
                        return i & 1

                    answer(p, m, t, observe, r)
                    want = range(t+1-logs(m+1, t), t+1) if t >= h else ()
                    self.assertEqual(found, list(want))
        for m, t, r in ((-1, 0, 0), (2, -1, 0), (2, 0, -1)):
            with self.assertRaises(ValueError):
                answer(p, m, t, self.fail, r)

    def test_ordinary_trace(self):
        p = Program(("001",))
        b = log2(panel(p).P)
        for m in (0, 1, 2):
            requests = [(t, address(b, m, t), 1) for t in range(512)]
            _, samples = sample(encode(p, "1"), requests)
            observe = list(map(int, samples)).__getitem__
            for r in (0, 3, 247, 499):
                for t in range(r, len(samples)):
                    self.assertEqual(answer(p, m, t, observe, r),
                                     query(p, m, t, observe, r))
