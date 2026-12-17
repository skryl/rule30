import os
import unittest

from research.general.orbits.orbits import sample
from research.queue_veto.aperture.queue_veto_aperture import full, gate_run, seed
from research.general.rule30.rule30 import Row


class ApertureTests(unittest.TestCase):
    def test_one_cell(self):
        self.assertEqual(len(seed(0)), 87)
        self.assertEqual([29 + k for k, (a, b) in enumerate(zip(seed(0), seed(1))) if a != b],
                         [115])

    def test_all_edges(self):
        # Exactly six free eastern bits in the cone of the five output sites.
        for b in "01":
            for tail in range(64):
                x = Row("010101100010111110" + b + format(tail, "06b"), 266)
                _, (arrival,) = sample(x, [(10, 276, 5)], backend="python")
                self.assertEqual(arrival, "0110" + b)

    def test_controller(self):
        for b in (0, 1):
            ordinary = gate_run(b)
            changed = gate_run(b, diagnostic=True)
            self.assertEqual(ordinary[1], "010101100010111110" + str(b))
            self.assertEqual(ordinary[1], changed[1])
            self.assertEqual(ordinary[2:], ("0110" + str(b), (13, 3)[b]))
            self.assertEqual(changed[2:], ("0110" + str(1-b), (3, 13)[b]))

    @unittest.skipUnless(os.getenv("TRACK_CHIME_OCTET_FULL"), "million-tick raw replay")
    def test_full(self):
        self.assertEqual(full(0)[1:], ("01100", 2, False, False))
        self.assertEqual(full(1)[1:], ("01101", 3, False, True))


if __name__ == "__main__":
    unittest.main()
