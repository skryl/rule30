import unittest

from research.general.beat_wake.beat_wake import check


class BeatWakeTests(unittest.TestCase):
    def test_pure(self):
        _, result = check([format(j, "05b") for j in range(32)])
        self.assertEqual([w for w, (ok, _) in result.items() if ok], ["11011"])
        self.assertEqual(result["11011"], (True, None))
        self.assertEqual(result["11000"], (False, 56))
        self.assertEqual(sum(t is not None for _, t in result.values()), 31)

    def test_common_east(self):
        for tail in ["001001110", "1101010111"]:
            _, result = check([format(j, "05b") for j in range(32)], tail)
            self.assertFalse(any(ok for ok, _ in result.values()))
            self.assertEqual(max(t for _, t in result.values()), 48)

    def test_reference(self):
        args = ["110", "011"]
        self.assertEqual(check(args, backend="python")[1], check(args)[1])
        for invalid in ([], [""], ["0", "0"], ["1", "11"]):
            with self.assertRaises(ValueError):
                check(invalid)
