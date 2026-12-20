from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_broadcast import (
    EXAMPLE, EXTRA, PACKETS, PATHS, Event, replay,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class BroadcastTests(TestCase):
    def test_receiver(self):
        for mode, path in enumerate(PATHS):
            phases = tuple(map(int, path))
            for choice, row in enumerate(PACKETS):
                for d, word in enumerate(row):
                    self.assertEqual(drive(phases, word),
                                     (phases, (d,) if choice == mode else ()))

    def test_register(self):
        for mode, path in enumerate(PATHS):
            phases = tuple(map(int, path+EXTRA[mode]))
            self.assertEqual(len(phases), 29)
            self.assertEqual(drive(phases, (1,)), (phases, (1, 1) if mode else (1,)))

    def test_middle_wins(self):
        # The earliest and middle dates are on opposite sides of the final sender.
        self.assertEqual(replay(EXAMPLE)[:7],
                         (308764961515639, 544402973158304, 114, 4, 6, 2, 'no highs'))

    def test_order(self):
        events = (Event(1, 1, 31), Event(0, 0, 1), Event(2, 1, 1))
        self.assertEqual(replay(events)[:7],
                         (307631543361889, 542399842221684, 114, 2, 3, 1, 'growing'))
        self.assertEqual(replay((events[2],)+events[:2])[:7],
                         (307631543361889, 529679934539384, 114, 0, 3, 1, 'growing'))

    def test_wait(self):
        self.assertEqual(replay([Event(1, 0, 1)])[2:7], (85, 0, 0, 1, 'no highs'))

    def test_invalid(self):
        for example in ((), (EXAMPLE[0],)*2, (Event(-1, 0, 0),),
                        (Event(0, 2, 0),), (Event(0, 0, 32),)):
            with self.assertRaises(ValueError):
                replay(example)
