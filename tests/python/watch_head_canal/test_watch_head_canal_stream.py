from unittest import TestCase

from research.watch_head_canal.stream.watch_head_canal_stream import separation, visits


class Stream(TestCase):
    def test_live_tape(self):
        events = list(visits(100))
        self.assertEqual([e.tape for e in events[:7]],
                         ["1", "1", "101", "011", "11", "11", "1101"])
        self.assertEqual([e.tick for e in events[:4]], [0, 196, 108260, 894948])
        self.assertEqual(next(e.index for e in events if e.marked), 1)
        self.assertTrue(all(a.writes or b.writes for a, b in zip(events, events[1:])))

    def test_separation(self):
        for e in visits(60):
            n = separation(e.tick)
            self.assertLess(e.tick, 1142+129*n)
            if n:
                self.assertGreaterEqual(e.tick, 1142+129*(n-1))
