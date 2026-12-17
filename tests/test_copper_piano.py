from itertools import product
from unittest import TestCase

from research.copper.aria.copper_aria import plate
from research.copper.piano.copper_piano import age, check, encode, layout, latch


class TestPiano(TestCase):
    def test_timing(self):
        for payload, word, index in product(("00", "1101"), ("0", "11", "10110"), (0, 1, 177)):
            setup = layout(payload, encode(word), index)
            self.assertGreater(setup.links, setup.tick + 1)
            terminal = list(latch(payload).program.states(encode("0"), 1))[1][1]
            duration = age(setup.command + 1, terminal) - age(setup.command, encode("0"))
            self.assertEqual(duration, 2098689 << setup.command)
            delta = setup.tick + setup.period * duration - setup.due
            self.assertIn(delta, range(129))

    def test_clock(self):
        for payload, word, index in product(("00", "01", "1101"), ("0", "11", "011", "10111"), range(15)):
            k = layout(payload, encode(word), index).command
            states = list(latch(payload).program.states(encode(word), k + 40))
            event = check(payload, word, index)
            if states[k] == (0, encode("0")):
                self.assertIsNotNone(event)
            if event is not None:
                self.assertEqual(event, (k + 1, 1, "0" * 9 + "1" + "0" * 9))
                self.assertEqual(states[k + 40], (0, encode("0")))

    def test_cable(self):
        for n in (1, 4, 9):
            self.assertEqual(plate(n, 1)[1], 73 + 129 * n)
            self.assertIsNone(plate(n, 1, edit=True)[1])
