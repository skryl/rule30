from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_race import (
    AIM, ENTER, layer, load, program, read, replay,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class RaceTests(TestCase):
    def test_each_timer_letter(self):
        for right, cancel in ((False, ENTER[1]), (True, AIM[0])):
            for d in range(5):
                data = layer(right, d)
                self.assertEqual(drive((4,)*6, data), ((4,)*6, (d,)))
                self.assertEqual(drive(cancel, data), (cancel, ()))

    def test_continuations(self):
        u, v = (2, 0), (1, 3, 2, 1, 0)
        for x, i, j in ((0, 0, 0), (1, 0, 3), (2, 1, 0), (3, 1, 1), (0, 4, 2)):
            d = min(2*i, 2*j+1)
            raw, node = load(u, v, x, i, j)
            t = 0
            for _ in range(6*d+6):
                width = raw.length[node]
                raw, node = raw.sweep(node, t % 5)
                t += width
            self.assertEqual(read(raw, node, t),
                             (4, (u if i <= j else v)+(4,)*(x+2*d)))

    def test_mask(self):
        for x, i, j, expected in (
            (0, 0, 0, (12695674, 48963754, 27, 'left', 0, 'no highs')),
            (1, 1, 2, (224719721968713764, 701324302425503254, 39, 'left', 5, 'no highs')),
            (1, 2, 1, (393614404323764, 660493017191564, 45, 'right', 7, 'growing')),
            (0, 2, 1, (393614404323759, 660493017191164, 45, 'right', 6, 'no highs')),
        ):
            self.assertEqual(replay(x, i, j)[:6], expected)
        self.assertEqual(replay(1, 2, 1, 31, 4).result, 'no highs')
        self.assertEqual(replay(1, 1, 2, 2, 31).result, 'growing')

    def test_invalid(self):
        with self.assertRaises(ValueError):
            program(-1)
        with self.assertRaises(ValueError):
            load((), (), 0, -1, 2)
        with self.assertRaises(ValueError):
            load((), (5,), 0, 0, 0)
