import os
import unittest

from research.forward_loom_bobbin.overview.forward_loom_bobbin import B, P
from research.tag_relay_apex.bobbin_distaff.tag_relay_apex_bobbin_distaff import program, replay


class DistaffTests(unittest.TestCase):
    def test_substitution(self):
        self.assertEqual(program(B+P+B), (10,)*3+(6, 4, 4)+(10,)*3+(15,)*5)
        for w in ("0", B+"00001"):
            with self.assertRaises(ValueError):
                program(w)
        for r, s in ((3, 2), (2, 4), (-3, 3)):
            with self.assertRaises(ValueError):
                replay(r, s)

    def test_both_directions(self):
        for u, v in ((0, 0), (1, 0), (0, 2), (5, 6), (14, 9)):
            a, b = (replay(5*u+q, 5*v+5-q) for q in (2, 4))
            self.assertEqual(a.finish, b.finish)
            self.assertEqual(a.finish, 404470+263280*(u+v))
            self.assertEqual(a.edit, (122164+263280*u, 151))
            self.assertEqual(b.edit, (227476+263280*u, 151))
            self.assertEqual((a.message_bit, b.message_bit), (1, 0))
            self.assertEqual(a.ordinary[-6:], (1, 0, 1, 0, 1, 0))
            self.assertEqual(b.ordinary[-6:], (9, 11, 4, 12, 3, 5))
            self.assertEqual(a.edited[-6:], b.ordinary[-6:])
            self.assertEqual(b.edited[-6:], a.ordinary[-6:])

    @unittest.skipUnless(os.environ.get("DISTAFF_FULL") == "1", "two full Selvedge panels")
    def test_physical(self):
        for r in (2, 4):
            self.assertEqual(replay(r, 5-r, full=True).changed, (406585,))
