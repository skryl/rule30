from research import REPO_ROOT
import unittest

from research.general.traveling_nor import front_nor
from research.general.traveling_nor import front_nor_certificate


class TravelingNor(unittest.TestCase):
    def test_chain_and_single_cell_payload(self):
        front_nor.check()

    def test_signal_first_arrivals(self):
        payload = "000"
        w, z = front_nor.prepare(payload, 0, 1)
        _, u = front_nor.prepare(payload, 1, 1)
        self.assertEqual(u ^ z, 1 << (w - 17))
        t = 0
        for n in range(len(payload) + 1):
            i = w - 2456 - 2468 * n
            while t < 1943 + 1950 * n:
                self.assertFalse((u ^ z) & ((1 << (i + 1)) - 1))
                z, u = front_nor.tick(z), front_nor.tick(u)
                t += 1
            self.assertEqual(((u ^ z) >> i) & 1, 1)

    def test_generated_paths(self):
        from pathlib import Path
        root = REPO_ROOT
        for name, generated in front_nor_certificate.files():
            self.assertTrue((root / "Rule30" / f"{name}.lean").read_text() == generated, name)
