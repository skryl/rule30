"""One fixed seven-site seed per pin supplies the infinite alternating relay."""

from unittest import TestCase

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class EndlessTest(TestCase):
    def test_two_fixed_seeds(self):
        size = 4096 if EXE.is_file() else 48
        sessions = [(0, size)]
        if EXE.is_file():
            sessions.extend((4096*k, 4) for k in (1, 2))
        windows = [(0, -7, 7), (1, -4, 4), (2, -3, 3)]
        for start, n in sessions:
            # At tick start+i+3, rays 7+2i, 6+2i and 5+2i.
            for i in range(n):
                windows.append((start+i+3, start-i-4, 3))
            windows.append((start+n+3, start-n-2, 1))
        for c in range(2):
            row = Row(f'110110{c}', -7)
            _, samples = sample(row, windows)
            out = iter(samples)
            self.assertEqual(next(out), row.data)
            self.assertEqual(next(out), f'10{1-c}{c}')
            self.assertEqual(next(out), f'{c}11')
            for start, n in sessions:
                live = 1-c
                for i in range(n):
                    self.assertEqual(next(out), f'{i%2}0{live}')
                    live ^= i % 2
                self.assertEqual(next(out), str(live))
