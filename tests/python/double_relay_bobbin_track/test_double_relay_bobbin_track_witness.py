import unittest
from itertools import product

from research.double_relay_bobbin_track.witness import double_relay_bobbin_track_witness as witness
from research.double_relay_bobbin_track.locator.double_relay_bobbin_track_locator import record
from research.double_relay_bobbin_track.origin.double_relay_bobbin_track_origin import start
from research.double_relay_bobbin_track.retry_sparse.double_relay_bobbin_track_retry_sparse import Reader, nominal
from research.general.rule30.rule30 import Program, words


class WitnessTests(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.cut = witness.replay()

    def test_physical_edit(self):
        trial = self.cut
        x, y = trial.columns
        self.assertEqual(trial.date, 33)
        self.assertEqual(x[:33], y[:33])
        self.assertNotEqual(x[33], y[33])
        self.assertEqual(trial.moving_date, 32320)
        self.assertEqual(trial.moving_bits, (0, 1))
        self.assertEqual(trial.times, (0, 3136, 28224, 228928, 1834560))
        self.assertEqual(trial.changed, (0, 3136, 28224, 40512, 269888))

    def test_corruption_cannot_restore_clock(self):
        p = Program(("1",))
        reader = Reader(p, 3)
        sites = tuple(k for i in range(4) for k in reader.dates(i))
        high = tuple(self.cut.columns[0][k] for k in sites)
        self.assertEqual(len(set(sites)), len(sites))
        count = 0
        for values in product((0, 1), repeat=8):
            data = dict(zip(sites, values))
            if nominal(p, 3, 1, 4, data.__getitem__) == self.cut.times[4]:
                count += 1
                self.assertEqual(values[::2], high[::2])
        # A high head does not consult the second bit.
        self.assertEqual(count, 16)

    def test_accepts(self):
        p = Program(("",))
        for word in words(2):
            core, age = start(p, word)
            readings = tuple(a for a, _ in record(core, age, 0, 50))
            for candidate in words(2):
                self.assertEqual(witness.accepts(p, 0, candidate, readings.__getitem__),
                                 candidate == word)

    def test_bad_dates_need_no_input(self):
        p = Program(("",)*8)
        for t in range(100):
            self.assertFalse(witness.ring(p, 0, self.fail, t))


if __name__ == "__main__":
    unittest.main()
