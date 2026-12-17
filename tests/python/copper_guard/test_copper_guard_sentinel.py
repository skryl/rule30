from unittest import TestCase

from research.copper_guard.sentinel.copper_guard_sentinel import direct, exhaustive, guard, program, replay
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program


class TestGuardSentinel(TestCase):
    def test_compile(self):
        self.assertEqual(guard("10"), "0100")
        self.assertEqual(program(Program(("11", "", "0"))).rules,
                         ("", "0101", "", "", "", "00"))
        with self.assertRaises(ValueError):
            replay(Program(("",)), "x")
        with self.assertRaises(ValueError):
            replay(Program(("",)), "", -1)

    def test_small_programs(self):
        self.assertEqual(exhaustive(), 5033)

    def test_true_empty(self):
        p = Program(("1",))
        for i in range(7):
            contacts = replay(p, "0"*i, i)
            self.assertEqual(len(contacts), i+1)
            self.assertIsNone(contacts[-1].inside)
            self.assertEqual(contacts[-1].mirage, contacts[-1].strobe)

    def test_false_empty(self):
        contacts = replay(Program(("1",)), "1", 128)
        self.assertEqual(contacts[0].command, 150)
        for a, b in zip(contacts, contacts[1:]):
            self.assertEqual(b.command, a.command+24)
            self.assertEqual(b.inside, a.command+12)
            self.assertLess(a.strobe, b.mirage)
            self.assertLess(b.mirage, b.strobe)
            self.assertEqual(b.tape, "1")

    def test_direct(self):
        name, count, found = direct(native=EXE.is_file())
        self.assertTrue(name)
        self.assertEqual(count, 32)
        self.assertEqual(found, ((4, 65, 225), (6, 305, 945),
                                 (8, 1265, 3825), (10, 5105, 15345)))
