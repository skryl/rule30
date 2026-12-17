import unittest

from research.compass_bell_seven_sound.chorus.compass_bell_aperture_seven_sound_chorus import (
    BREAK, CYCLE, SHORT, STOCK, TARGET, appointments, compatible, guard, panels,
)
from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program


class ChorusTests(unittest.TestCase):
    def test_ordinary_cones(self):
        self.assertEqual(panels(STOCK), CYCLE + (CYCLE[0],))
        self.assertEqual(panels(STOCK | (1 << 29)), CYCLE + (BREAK,))
        self.assertNotIn(BREAK, CYCLE)

    def test_exhaustive_guard(self):
        feasible = [z for z in range(8192) if compatible(z)]
        self.assertEqual(sum(z < 4096 for z in feasible), 764)
        self.assertEqual([z for z in feasible if guard(z)], [0x17A5])
        negative = [z for z in feasible if z < 4096]
        for mask in range(4096):
            if mask.bit_count() < 6:
                self.assertTrue(any(not (z ^ 0x7A5) & mask for z in negative))

    def test_singleton(self):
        p = Target(Program(("1",)), 0)
        first, second = appointments(p, "1", 13)
        self.assertEqual((first.command, first.head), (1, 0))
        self.assertEqual((second.command, second.head, second.train), (13, 1, True))
        self.assertEqual(second.short_age, launch(39, SHORT))
        self.assertEqual(second.real_age, launch(39, TARGET))
        self.assertEqual(second.real_age-second.short_age, 1 << 71)

    def test_delayed(self):
        p = Target(Program(("1",)), 0)
        for k in (3, 20, 50):
            hits = tuple(appointments(p, "0"*k+"1", 4*k+90))
            self.assertTrue(any(hit.train for hit in hits))
            self.assertTrue(all(hit.command > 4*k or not hit.head for hit in hits))

    def test_unmarked(self):
        p = Target(Program(("10", "0")), 1)
        records = tuple(appointments(p, "10", 120))
        self.assertEqual(len(records), 10)
        self.assertTrue(all(event.head == 0 for event in records))
        self.assertFalse(tuple(appointments(p, "", 120)))
