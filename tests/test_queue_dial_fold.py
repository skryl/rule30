from itertools import product
from unittest import TestCase

from research.queue_dial.fold.queue_dial_fold import arrival, layout, replay, source
from research.queue_veto.front.queue_veto_front import flight


class DialFoldTest(TestCase):
    def test_layers(self):
        for d in range(3):
            for n in range(3):
                shapes = set()
                for symbols in product("01", repeat=n+1):
                    label = "".join(symbols)
                    layers, pinned, tape = layout(d, label)
                    self.assertTrue(pinned.startswith(label))
                    self.assertTrue(tape.endswith(layers[-1]))
                    shapes.add(tuple(map(len, layers)))
                    k, build, release, active, touch = source(d, label)
                    self.assertEqual(k, 16*len(pinned))
                    self.assertLess(build, release)
                    self.assertEqual(active-release, (label.count("1") % 2)*(6 << k))
                    self.assertEqual(touch-release, 8 << k)
                self.assertEqual(len(shapes), 1)
        self.assertEqual(source(0, "")[0], 240)
        self.assertEqual(source(1, "1")[0], 592)

    def test_prefix(self):
        for z in (1, 4, 0xABC0DE):
            self.assertEqual(arrival(z, 8192), flight(z, 8192))

    def test_arrival(self):
        for d, words in ((0, ("0", "1", "01", "11")), (1, ("0", "1"))):
            for word in words:
                expected = (None, None) if word.count("1") % 2 else (330, 331)
                self.assertEqual(replay(d, word)[1:], expected)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            layout(-1, "1")
        with self.assertRaises(ValueError):
            layout(0, "2")
