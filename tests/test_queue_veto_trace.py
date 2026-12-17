"""Causal samples on the shortened uninterrupted receiver."""
from unittest import TestCase

from research.queue_veto.trace.queue_veto_trace import layout, replay, survey


class Trace(TestCase):
    def test_writes(self):
        _, sites, date, origin, report = layout("011")
        self.assertEqual(sites, [(0, 1618), (2, 1611), (9, 1611),
                                 (11, 1604), (18, 1604)])
        self.assertEqual((date, origin, report), (37, 1589, 5011))
        for switches, expected in (("00000", ("11011", 0, 5011)),
                                   ("00001", ("11011", 1, None)),
                                   ("01000", ("11110", 1, None)),
                                   ("01100", ("11111", 0, 5011)),
                                   ("10000", ("11110", 1, None))):
            self.assertEqual(replay("011", switches)[1:], expected)
            self.assertEqual(replay("011", switches, "python")[1:], expected)

    def test_small(self):
        self.assertEqual(survey(0)[1], 4)
        self.assertEqual(survey(1)[1], 32)

    def test_domain(self):
        self.assertEqual(layout(""), layout("0"))
        with self.assertRaises(ValueError):
            layout("120")
        with self.assertRaises(ValueError):
            replay("011", "10")
        with self.assertRaises(ValueError):
            survey(-1)
