import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_cascade import replay
from research.general.orbits.orbits import EXE


class SelectBankCascadeTests(unittest.TestCase):
    def test_short_blank_seed(self):
        engine, paths, tables, trials = replay("small", "python")
        self.assertEqual(engine, "python")
        self.assertEqual(paths[0].emissions, (1026, 1038, 1226))
        self.assertEqual(tables["commands", 2], (0, 0, 0, 1))
        self.assertEqual(tables["prior", 2], (0, 1, 0, 0))
        self.assertEqual(trials["prior", 2], ((0, 4, 0),))
        self.assertEqual(paths[1].emissions[1:], paths[2].emissions[1:])
        self.assertNotEqual(paths[1].commands[0], paths[2].commands[0])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the compiled load")
    def test_compiled(self):
        _, paths, tables, trials = replay()
        self.assertEqual(len(paths), 17)
        self.assertEqual(paths[0].emissions, (880, 925, 107930))
        self.assertEqual(tables["commands", 1], (0, 1))
        self.assertEqual(tables["commands", 2], (0, 1, 0, 0))
        self.assertEqual(tables["prior", 1], (1, 0))
        self.assertEqual(tables["prior", 2], (0, 0, 0, 1))
        self.assertEqual(trials["prior", 2], ((0, 6, 1),))
        self.assertEqual(trials["commands", 2], ((0, 6, 0),))
        for k in range(10):
            self.assertEqual({p.commands for p in paths[k:k+8]}, set(product(range(2), repeat=3)))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for four short ranks")
    def test_variable_mask(self):
        _, paths, tables, trials = replay("four")
        self.assertEqual(paths[0].arrivals[-1], 243935)
        self.assertEqual({p.masks[-1] for p in paths}, {0, 1})
        self.assertEqual(tables["commands", 3], (0, 0, 0, 1, 0, 0, 0, 0))
        self.assertEqual(trials["prior", 3], ((0, 2, 1),))
        self.assertEqual(trials["commands", 3], ((2, 6, 0),))
        for k in range(18):
            self.assertEqual({p.commands for p in paths[k:k+16]}, set(product(range(2), repeat=4)))
