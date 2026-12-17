from unittest import TestCase

from research.queue_dial.unison.queue_dial_unison import Plan, plans, replay


class DialUnisonTest(TestCase):
    def test_rates(self):
        for n in range(6):
            for two in (False, True):
                a, b = plans(n, two)
                for p in (a, b):
                    self.assertEqual(p.scale % 2, 1)
                    self.assertGreater(p.launch, p.early+2)
                    self.assertEqual(p.offset > 0, two)
                self.assertEqual(a.launch, b.launch)
                self.assertEqual(a.early == b.early, two)

    def test_both_dates(self):
        self.assertEqual(plans(0, True), (
            Plan(91783, 176503296, 38381727744, 719590748160),
            Plan(453, 38205224448, 38381727744, 719590748160)))
        self.assertEqual(plans(0)[0].launch, 23027220711936)

    def test_shared_physical_path(self):
        quiet = (None, None)
        report = (330, 331)
        for two in (False, True):
            _, (a, b) = replay(two)
            self.assertEqual(a[2], (quiet, report))
            self.assertEqual(b[2], (report, quiet))
            if two:
                self.assertEqual((a[1], b[1]), (681209020406,)*2)
