import unittest
from collections import deque

from research.double_relay.bobbin_script_latch import double_relay_bobbin_script_latch as latch
from research.two_ray.overview.two_ray import State


def literal_zeros(n):
    """Run the ordinary appendants on X(0^n) to exhaustion for a tiny test."""
    table = ("001000000000", "000100000000", "10000000", "01000000",
             "001000000000", "000100000000", "", "")
    queue = deque("10000000"*n)
    stream = []
    while queue:
        phase = len(stream) % 8
        high = queue.popleft() == "1"
        stream.append(high)
        if high:
            queue.extend(table[phase])
    return stream


class LatchTests(unittest.TestCase):
    def test_literal_reader_and_compression(self):
        # First interval returns 8 lows, second returns none. Both are
        # long at height zero. No generation dates enter the literal reader.
        ticks = literal_zeros(264)
        self.assertEqual(len(ticks), 40*264)
        self.assertEqual(latch.Reader(0).literal(ticks), [40*256+20*15])
        reader = latch.Reader(0)
        self.assertEqual(reader.compressed(264, 0), (5, None))
        self.assertEqual(reader.compressed(8, 0), (5, 20*15))
        # The short second interval and different first-group parity are quiet.
        self.assertEqual(latch.Reader(0).literal(literal_zeros(136)), [])

    def test_growing_quiet_control(self):
        records = list(latch.replay((("incX", 0),), State(0, 0, 0), 36))
        self.assertTrue(all(r.pulse is None for r in records))
        self.assertTrue(all(r.sweeps in (15, 16) for r in records))

    def test_repeats_in_both_encodings(self):
        for compact, n in ((False, 5), (True, 11)):
            records = list(latch.replay((("halt",),), State(0, 0, 0), n+3, compact))
            self.assertTrue(all(r.pulse is None for r in records[:n-1]))
            fired = records[n-1:]
            self.assertEqual([r.pulse % 8 for r in fired], [4]*4)
            self.assertTrue(all(r.pc == 17 for r in fired))
            self.assertTrue(all(r.sweeps == 16+compact for r in fired))
            for old, new in zip(fired, fired[1:]):
                self.assertLess(old.pulse, old.commands)
                self.assertLess(old.commands, new.pulse)

    def test_rewindable_fork(self):
        for grow in (False, True):
            source = latch.replay(latch.deck.fork(grow), State(3, 0, 0), 67)
            self.assertEqual([r.block for r in source if r.pulse is not None],
                             [] if grow else [64, 65, 66, 67])


if __name__ == "__main__":
    unittest.main()
