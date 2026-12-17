import unittest

from research.general.branches.branch import INVERSE_EXE
from research.tag_relay_apex.loss_detect.tag_relay_apex_loss_detect import (DAMAGED, TRANSIENT, detect, pattern,
                                        probes, test as scan)
from research.tag_relay_apex.siren_retry.tag_relay_apex_siren_retry import certificate, replay


class DamagedReception(unittest.TestCase):
    def test_certified_template(self):
        self.assertEqual(certificate()["report"], TRANSIENT)
        for m in (0, 1, 8, 372):
            a = pattern(m, False)
            b = pattern(m, True)
            self.assertEqual(b[:7], DAMAGED)
            self.assertEqual(len(b), 395*m+34)
            self.assertEqual(len(b), len(a)+5)
            self.assertEqual(len(probes(m)), m)
            for k, p in enumerate(probes(m)):
                self.assertIn(p, range(395*k+417, 395*k+424))
                self.assertEqual((a[p], b[p+5]), ("1", "1"))
            self.assertEqual(detect(b[:-1], m), ())
            for dense in (False, True):
                self.assertEqual(detect(b, m, dense=dense), (0,))
                self.assertEqual(detect("00000"+a, m, dense=dense), (0,))
                self.assertEqual(detect(a, m, dense=dense), ())

    def test_probe_is_needed(self):
        a = pattern(8, True)
        for p in probes(8):
            edited = a[:p+5]+"0"+a[p+6:]
            self.assertEqual(detect(edited, 8), ())

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_every_delivery_damaged(self):
        result = replay("1", 6, range(6))
        self.assertEqual(result.hits, ())
        for dense in (False, True):
            self.assertEqual(scan(result.column, 8, False, dense=dense), ())
            self.assertEqual(scan(result.column, 8, True, dense=dense), (54244, 71624, 89004))
            self.assertEqual(detect(result.column, 8, dense=dense), (54244, 71624, 89004))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_mixed(self):
        result = replay("1", 6, [1, 4], right="1011")
        for dense in (False, True):
            self.assertEqual(scan(result.column, 8, False, dense=dense), (54249, 89009))
            self.assertEqual(scan(result.column, 8, True, dense=dense), (71624,))
            self.assertEqual(detect(result.column, 8, dense=dense), (54244, 71624, 89004))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_controls(self):
        for seed in ("10", "0", ""):
            result = replay(seed, 2, [0, 1], right="110010")
            self.assertEqual(detect(result.column, 8), ())
            self.assertEqual(detect(result.column, 8, dense=True), ())


if __name__ == "__main__":
    unittest.main()
