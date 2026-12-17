import unittest

from research.compass_growth.counter_stored.compass_growth_counter_stored import Deferred, Probe, State, encode, run, tick
from research.compass_growth.counter_walker.compass_growth_counter_walker import (
    BOOT, DUE, Mark, advance, check, evolve, inverse, past, position, turn,
)


def later(probe, j):
    """Forward Rule 30 on a clipped suffix, valid also after an intervention."""
    def suffix(h):
        bits = probe.suffix(h)
        raw = evolve(int(bits[::-1], 2), j)
        return format(raw, f"0{len(bits)}b")[::-1]
    return Probe(probe.width+2*j, suffix)


class WalkerTests(unittest.TestCase):
    def test_complete_inverse(self):
        for n in range(1, 10):
            for x in range(1 << n):
                bits = format(evolve(x, 1), f"0{n}b")[::-1]
                self.assertEqual(inverse(bits), format(x, f"0{n}b")[::-1])

    def test_even_and_odd_motion(self):
        self.assertEqual(advance(BOOT, None), (DUE, None))
        for duration in range(1, 101):
            mark = DUE
            for j in range(duration):
                self.assertEqual(mark, position(duration, j))
                if j:
                    self.assertNotEqual(mark, DUE)
                if mark.outbound or mark == DUE:
                    nxt = turn(mark.site, duration)
                else:
                    nxt, event = advance(mark, None)
                    self.assertIsNone(event)
                self.assertLessEqual(abs(nxt.site-mark.site), 1)
                mark = nxt
            self.assertEqual(mark, DUE)

    def test_current_row_only_after_flip(self):
        for op in (("halt",), ("incY", 0), ("decX", 0, 0)):
            word = encode((op,), State(0, 0, 0))
            visit, = run(word, 1)
            for flipped in (False, True):
                probe = visit.probe
                if flipped:
                    probe = probe.flip(visit.read.gate.port)
                mark = DUE
                delay, read = tick(0, probe)
                self.assertEqual(isinstance(delay, Deferred), flipped)
                self.assertEqual(read.gate.bit, 1-int(flipped))
                for j in range(17):
                    current = later(probe, j)
                    self.assertEqual(tick(0, past(current, j)), (delay, read))
                    mark, result = advance(mark, current)
                    self.assertEqual(mark, Mark(j+1, True))
                    self.assertEqual(result, None if j else read)

    def test_large_turn_boundaries(self):
        word = encode((("decX", 0, 1), ("halt",)), State(0, 1, 1))
        events = list(check(word, 3))
        self.assertEqual([e[2] for e in events], [
            10206155114059530241, 2380270341112765054977, 603950490242227785826305,
        ])
        self.assertEqual([e[3] for e in events], [1, 0, 1])
        self.assertEqual([e[1].gate.alarm for e in events], [False, False, True])

    def test_shortcuts_match_literal_rewind(self):
        word = encode((("incX", 0),), State(0, 0, 0))
        for entry in run(word, 3):
            for j in (0, 1, 4, 7, 50):
                raw = later(entry.probe, j)
                self.assertEqual(tick(0, past(raw, j)), tick(0, past(raw, j, marker=True)))
            r = entry.remaining
            self.assertLess(r, 256*entry.probe.width)
            self.assertLessEqual(r//512, entry.probe.width//2)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            advance(Mark(-1, True), None)
        with self.assertRaises(ValueError):
            past(Probe.marker(1), 2)
        with self.assertRaises(ValueError):
            position(1, 2)
