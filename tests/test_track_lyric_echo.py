from itertools import product
from random import Random
import unittest

from research.track_lyric.echo.track_lyric_echo import Drum, echoes, listen, replay
from research.track_lyric.station.track_lyric_probe import edge
from research.track_lyric.sync.track_lyric_sync import alert
from research.general.rule30.rule30 import Program


def lattice(word):
    """Literal synchronous gate and echo updates, including empty lanes."""
    n = len(word)
    before, old = [None]*(n+1), [None]*(n+1)
    wave = [0]*(n+1)
    pilot, hop = 0, 2
    markers = {}
    for j in range(n):
        if hop == 2:
            markers[j] = pilot
        pilot += hop
        hop = 5-hop
    for t in range(1, 3*n):
        now = [None]*(n+1)
        if t <= n:
            now[0] = (*map(int, word[t-1]), t == n)
        for j in range(1, n):
            if old[j-1] and before[j-1]:
                a, _, flag = old[j-1]
                b, c, _ = before[j-1]
                now[j] = (a ^ (b | c), b, flag)
        echo = [0]*(n+1)
        for j in range(n):
            echo[j] = wave[j+1]
            if now[j] and now[j][2]:
                a, b, _ = now[j]
                echo[j] |= a | b | 2*(markers.get(j) == t) | 4*(old[j] is None)
        if t >= n and (t-n) % 2 == 0:
            yield tuple(bool(echo[0] & i) for i in (1, 2, 4))
        else:
            assert not echo[0]
        wave = echo
        before, old = old, now


class Signals(unittest.TestCase):
    def test_packed_wires(self):
        for n in range(1, 6):
            for pairs in product(("00", "01", "10", "11"), repeat=n):
                self.assertEqual(list(echoes(pairs)), list(lattice(pairs)))

    def test_dyadic_color(self):
        drum = Drum()
        for t in range(1, 40000):
            drum.step()
            self.assertEqual(drum.color, (t.bit_length()-1) % 3)

    def test_timed_color(self):
        rng = Random(333)
        seen = set()
        for n in (12, 24, 48, 96):
            for _ in range(30):
                word = rng.choices(("00", "01", "10", "11"), k=n)
                h = edge(word)
                if h <= 2*n//3:
                    continue
                a = listen(echoes(word))
                self.assertEqual(a.last, 2*h)
                self.assertEqual(a.alarm, alert(h))
                self.assertEqual(a.lag, 2*n-2)
                seen.add(a.alarm)
        self.assertEqual(seen, {False, True})

    def test_raw(self):
        _, answers = replay(Program(("0",)), "1", 34880, "python")
        self.assertEqual(len(answers), 1)
        t, n, a, overlap = answers[0]
        self.assertEqual((t, n, a.last, t+a.lag), (34880, 24576, 35778, 84030))
        self.assertFalse(a.alarm)
        self.assertFalse(overlap)

    def test_input(self):
        with self.assertRaises(ValueError):
            listen(echoes([]))
        with self.assertRaises(ValueError):
            listen([(True, False, False)])
