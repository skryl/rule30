"""Guard isolation, controlled loss of a datum and repeated reads after the last write."""
from random import Random
from unittest import TestCase
from research.general.ring_choice.ring_choice import search
from research.general.ring_choice.ring_choice_store import Store, guard
from research.general.ring_scan.ring_scan import COLD, scan


class RingChoiceStore(TestCase):
    def test_reset(self):
        rng = Random(3001)
        for n in [0, 1, 2, 3, 6, 13, 33, 66]:
            for m in [0, 1, 2, 15, 127, 411]:
                word = tuple(rng.randrange(2) for _ in range(m))+guard(n)
                for _ in range(n):
                    word, end = scan(word)
                    self.assertEqual(end, COLD)
                    self.assertEqual(word[-2:], (0, 0))

    def test_codebook(self):
        for k, depth in [(1, 4), (2, 4), (3, 10), (4, 18), (5, 66)]:
            f = Store(search(k, depth))
            cmds = tuple(f'{j:0{k}b}' for j in range(1 << k))
            actual = f.sample(f.install(cmds), len(cmds)+2)
            self.assertEqual(actual, cmds+(cmds[-1],)*2)

    def test_controls(self):
        f = Store(search(4, 66))
        p = ('.', '1010', '.', '.', '1001', '.', '-', '.', '0111')
        raw = list(f.install(p))
        d = f.aperture(12)
        y = ('0000',)+('1010',)*3+('1001',)*2+('0000',)*2+('0111',)*4
        self.assertEqual(f.sample(raw, 12, d), y)
        self.assertEqual(f.sample(raw, 12, d+87), y)
        raw[f.marker(1, '1010')] = 0
        self.assertEqual(tuple(raw), f.install(('.', '-')+p[2:]))
        self.assertEqual(f.sample(raw, 12), ('0000',)*4+y[4:])
        # Any bit at a port complements its whole time trace.
        raw[f.port(5)] ^= 1
        self.assertEqual(f.sample(raw, 12)[4:], ('1001', '0110')+y[6:])
        # An arbitrary prefix cannot affect a subsequent guarded write.
        rng = Random(998)
        raw[:4*f.pitch] = [rng.randrange(2) for _ in range(4*f.pitch)]
        self.assertEqual(f.sample(raw, 12)[4:], ('1001', '0110')+y[6:])

    def test_inputs(self):
        f = Store(search(3, 10))
        with self.assertRaises(ValueError):
            f.install(['1100'])
        with self.assertRaises(ValueError):
            f.sample((), 2, f.aperture(2)-1)
        with self.assertRaises(ValueError):
            f.sample([2], 1)
