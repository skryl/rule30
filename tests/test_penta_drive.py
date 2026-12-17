import unittest
from itertools import product
from random import Random

from research.two_feedback.five.two_feedback_five import MAPS
from research.penta.drive.penta_drive import SWITCHED, local, replay


class DriveTests(unittest.TestCase):
    def test_interventions(self):
        random = Random(130)
        for b, s in product(range(2), range(5)):
            for _ in range(100):
                self.assertEqual(local(b, s, random.getrandbits(90)),
                                 (int(s == 4 and not b), [MAPS[b][s], SWITCHED[b][s]]))

    def test_full_cones(self):
        for b, s in product(range(2), range(5)):
            _, pulse, (normal, edited) = replay(b, s, "110001111000000011")
            self.assertEqual(pulse, int(s == 4 and not b))
            self.assertEqual(normal[0], MAPS[b][s])
            self.assertEqual(edited[0], SWITCHED[b][s])
            self.assertTrue(all(a != c for a, c in zip(normal, edited)))
