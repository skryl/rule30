import unittest

from research.double_tape_pent.debit.double_tape_pent_debit import bank
from research.double_tape.remote.double_tape_remote import patch
from research.double_tape.remote_beat.double_tape_remote_beat import RHYTHM, SHORT, SPATIAL
from research.general.orbits.orbits import sample


class RemoteBeat(unittest.TestCase):
    def test_all_five_states(self):
        for q in range(5):
            b = patch((), q)
            for r in (SPATIAL, SHORT, RHYTHM):
                self.assertEqual(r.scan(b), b.date-r.earlier if not q else None)
            _, words = sample(b.row, [(t, 6, 5) for t in range(105)])
            self.assertEqual(len({w[:4] for w in words[:101]}), 16)
            z = "".join(w[2] for w in words)
            self.assertEqual(len({z[j:j+5] for j in range(101)}), 32)
            self.assertNotIn(SHORT.word, z)
            self.assertNotIn(SPATIAL.word, words)

    def test_six_samples_and_a_live_edit(self):
        b = patch(bank(0, [(2, 0)]))
        self.assertEqual(SHORT.scan(b), 827266)
        self.assertIsNone(SHORT.scan(b, flip=(1, b.station-1)))


if __name__ == "__main__":
    unittest.main()
