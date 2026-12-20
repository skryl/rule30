from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_cover import (
    Witness, find, survey, verify,
)


class CoverTests(TestCase):
    def test_two_copies_needed(self):
        proof = Witness((4, 0, 2), (4, 0, 2), 2)
        self.assertTrue(verify((), (0,), (0,), proof))
        self.assertFalse(verify((), (0,), (0,), proof._replace(copies=1)))

    def test_both_flanks(self):
        proof = Witness((0, 3, 0, 1, 2), (0, 4, 0, 2, 2), 2)
        self.assertTrue(verify((4,), (0,), (0,), proof))
        self.assertFalse(verify((4,), (0,), (0,), proof._replace(before=proof.at_register)))
        self.assertFalse(verify((4,), (0,), (0,), proof._replace(copies=0)))

    def test_limits(self):
        self.assertIsNone(find((0,), (0,), (), limit=0))
        self.assertIsNone(find((), (3,), ()))
        with self.assertRaises(ValueError):
            survey(-1)

    def test_short_flanks(self):
        self.assertEqual(survey(3), (586, 586, 8, 25))
        for word in ((1,), (2,), (4,), (3, 4), (4, 0, 2, 3)):
            self.assertEqual(survey(2, word)[:2], (86, 86))
