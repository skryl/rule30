import os
import unittest

from research.queue_veto.rekey.queue_veto_rekey import adjusted, appointment, reference, replay


class RekeyTests(unittest.TestCase):
    def test_common_address(self):
        self.assertEqual(appointment(), (9223372036855331681, 1314330515251927106708,
                                         2637884402540709544536))
        for retry in (0, 1, 100):
            self.assertEqual(len({appointment(u, retry)[2] for u in range(2048)}), 1)
            self.assertEqual(len({appointment(u, retry)[0] for u in range(2048)}), 2048)

    def test_cut(self):
        for word in ("10", "01"):
            base = adjusted(word, 0)
            for mask in range(4):
                other = adjusted(word, mask)
                self.assertEqual(base.data[-39-base.start:], other.data[-39-other.start:])

    def test_first_copy(self):
        for word in ("10", "01"):
            self.assertEqual(reference(word)[1], word[0])

    @unittest.skipUnless(os.environ.get("REKEY_MASKS"), "eight complete moving traces")
    def test_all_masks(self):
        for word in ("10", "01"):
            checks = [replay(word, mask) for mask in range(4)]
            self.assertEqual({z.keys[2:] for z in checks}, {"00", "01", "10", "11"})
            self.assertEqual({z.opening for z in checks}, {149979, 158171, 215515, 223707})
            self.assertEqual({(z.residue, z.head) for z in checks}, {(987, int(word[0]))})


if __name__ == "__main__":
    unittest.main()
