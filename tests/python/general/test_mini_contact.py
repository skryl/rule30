import itertools
import unittest

from research.general.mini_contact.mini_contact import contacts, experiment, loaded, program, X_RAY, H_RAY, TARGET


class ContactTests(unittest.TestCase):
    def test_independent_cells(self):
        base, i = loaded(0, 0, 0)
        for x, h, d in itertools.product((0, 1), repeat=3):
            row, j = loaded(x, h, d)
            self.assertEqual(i, j)
            self.assertEqual(row ^ base, (x << (i+X_RAY)) |
                             (h << (i+H_RAY)) | (d << (i+TARGET)))

    def test_product(self):
        for x, h, d in itertools.product((0, 1), repeat=3):
            events = list(experiment(x, h, d))
            first, second = events[7], events[-1]
            self.assertEqual((first.ray, second.ray), (TARGET, TARGET))
            self.assertEqual((first.tick, second.tick), (25, 18005))
            self.assertEqual(first.bit, d ^ h)
            self.assertEqual(second.bit, d ^ (x & h))

    def test_substitutions(self):
        for f, u, b in itertools.product((0, 1), repeat=3):
            events = list(experiment(1, 0, 1, replace=f, controls=(u, b)))
            self.assertEqual(events[-1].bit, f ^ ((1-u) & b))

    def test_stored_change(self):
        events = list(experiment(0, 1, 0, replace=0))
        self.assertEqual(events[-1].bit, 1)

    def test_permanent_spread(self):
        a = list(contacts(count=80))
        self.assertEqual(a[0], (9, -25687, 0, 1))
        self.assertEqual(a[-1], (9+79*28, -25687-79*12, 0, 1))

    def test_late_spread(self):
        a = list(contacts(program("1011"), 0, 1, 24))
        self.assertEqual(a[0], (9+189*28, -25687-189*12, 0, 1))
        self.assertEqual(len(a), 24)
