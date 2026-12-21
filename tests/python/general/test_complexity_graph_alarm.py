from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.general.complexity import graph_alarm, parity
from research.general.orbits.orbits import EXE


class GraphAlarmTest(TestCase):
    def test_polarity(self):
        for name, word, accept in graph_alarm.examples():
            with self.subTest(name=name):
                state = 2
                for cmd in graph_alarm.prepare(word):
                    state = finger.UPDATE[int(cmd)][state]
                self.assertEqual(state != 2, accept)

    def test_terminator(self):
        for commands in ([], [1], [2, 0]):
            with self.assertRaises(ValueError):
                graph_alarm.prepare(commands)

    @skipUnless(EXE.is_file() and graph_alarm.alarm.PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_one_edge(self):
        for hit in (False, True):
            word = parity.commands(2, 0, 0, 1, {(0, 0, int(hit))})
            _, cutoff, tick = graph_alarm.watch(word)
            self.assertEqual(tick, cutoff-48 if hit else None)
