import re
import unittest
from pathlib import Path

from research.general.branches.branch import INVERSE_EXE
from research.tag_relay_apex.siren_retry.tag_relay_apex_siren_retry import certificate, replay


class SirenRetry(unittest.TestCase):
    def test_suffix_certificates(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "TagRelayApexLossCheck.lean"
        source = path.read_text()
        for name, actual in certificate().items():
            digits = re.search(r"def " + name + r" : Nat := (0x[0-9a-f]+)", source)
            self.assertEqual(actual, int(digits.group(1), 16), name)

    def test_invalid(self):
        for args in (("11", 2), ("1", 0), ("1", 2, [-1]), ("10", 2, [2])):
            with self.assertRaises(ValueError):
                replay(*args)

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_two_losses_and_delivery(self):
        a = replay("1", 6, range(5))
        self.assertEqual(a.labels, (13, 15, 12, 5, 5, 5))
        self.assertEqual(a.emitted, ("0000",)*3 + ("0110",)*3)
        self.assertEqual(a.received, ("0000",)*3 + ("0010", "0010", "0110"))
        self.assertEqual(a.high, (0, 0, 0, 0, 0, 1))
        self.assertEqual(a.hits, (89009,))
        self.assertEqual(a.remaining, "0110"*4)

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_fresh_delivery_and_final_loss(self):
        a = replay("1", 6, [3, 5], right="101101")
        self.assertEqual(a.received[3:], ("0010", "0110", "0010"))
        self.assertEqual(a.hits, (71629,))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_ordinary_rejects_attempted_losses(self):
        a = replay("10", 4, range(4), right="011")
        self.assertEqual(a.labels, (3, 6, 3, 6))
        self.assertEqual(a.received, a.emitted)
        self.assertEqual(a.received, ("0000",)*4)
        self.assertEqual(a.hits, ())


if __name__ == "__main__":
    unittest.main()
