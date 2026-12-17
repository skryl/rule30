"""On both input bits the moving ray edit forces an early response."""
from unittest import TestCase

from research.double_relay_bobbin_track.latch_duo_east_link.double_relay_bobbin_track_latch_duo_east_link import contacts, jump_mod, multiplier


class Sender(TestCase):
    def test_opposite(self):
        for b in range(2):
            nominal = list(contacts(b))
            for u in range(2):
                t, value, pair = nominal[u]
                self.assertEqual(value, b ^ u)
                self.assertEqual(any(pair), bool(value))
                self.assertEqual(nominal[u+2][1:], (value, pair))
                self.assertEqual(t % 7, (9+2*b) % 7)
            for edit in (0, 9+2*b):
                changed = list(contacts(b, when=edit))
                for u in range(2):
                    self.assertEqual(changed[u][1], 1-b ^ u)
                    self.assertEqual(changed[u][1:], changed[u+2][1:])
                self.assertFalse(any(nominal[b][2]))
                self.assertTrue(any(changed[b][2]))

    def test_collision(self):
        # The nominally active aperture can remain active after an edit.
        for b in range(2):
            self.assertTrue(all(any(q) for _, _, q in contacts(b, 1, when=9+2*b)))

    def test_jump(self):
        for w in (*range(40), 1 << 2000):
            self.assertIn(multiplier(w), (1, 2, 4))
            for m in (7, 1 << 20):
                self.assertEqual(jump_mod(1 << 89, w, m), 0)
