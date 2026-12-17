from itertools import product
from random import Random
import unittest

from research.general.rule30.rule30 import Program
from research.track_lyric.console.track_lyric_console import Line, replay
from research.track_lyric.echo.track_lyric_echo import echoes, listen


class Console(unittest.TestCase):
    def test_all_short_captures(self):
        for n in range(1, 6):
            for seed, pairs in enumerate(product(("00", "01", "10", "11"), repeat=n)):
                dirty = Line(16, seed)
                self.assertEqual(dirty.observe(pairs), listen(echoes(pairs)))

    def test_stale_flags(self):
        rng = Random(71)
        dirty = Line(500)
        for size in [48, 96, 3, 384, 24, 12, 192]:
            for _ in range(rng.randrange(70)):
                dirty.step()
            pairs = rng.choices(("00", "01", "10", "11"), k=size)
            self.assertEqual(dirty.observe(pairs), Line().observe(pairs))

    def test_all_ticks(self):
        rng = Random(3)
        for size in (3, 12, 24, 47):
            pairs = rng.choices(("00", "01", "10", "11"), k=size)
            expected = dict(zip(range(size, 3*size, 2), echoes(pairs)))
            bank = Line(3*size, 19)
            bank.reset()
            for tick in range(1, 3*size+5):
                result = bank.step(pairs[tick-1] if tick <= size else None,
                                   tick == size)
                bits = tuple(bool(x & 1) for x in (bank.occ, bank.ref, bank.done))
                self.assertEqual(bits, expected.get(tick, (False,)*3))
                self.assertEqual(result is not None, tick == 3*size-2)

    def test_single_run(self):
        _, answers = replay(Program(("1",)), "1", 35904, "python")
        self.assertEqual(len(answers), 1)
        end, size, answer = answers[0]
        self.assertEqual((end, size, answer.last, end+answer.lag),
                         (35904, 24576, 36802, 85054))
        self.assertFalse(answer.alarm)

    def test_empty(self):
        with self.assertRaises(ValueError):
            Line().observe([])


if __name__ == "__main__":
    unittest.main()
