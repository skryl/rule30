import unittest

from research.compass.scanner import compass_scanner as scan


class ScannerTest(unittest.TestCase):
    def test_influence(self):
        base = scan.replay(0, 3)
        changed = scan.replay(0, 3, (0,))
        self.assertEqual([r.inputs for r in base], ['010', '010', '101'])
        self.assertEqual([r.stored for r in base], [1, 1, 0])
        self.assertEqual([r.stored for r in changed], [0, 0, 0])
        self.assertEqual(scan.replay(3, 1)[0].stored, 0)

    def test_address(self):
        a = b = scan.start(19)
        for age in range(5):
            a, _ = scan.next_word(a)
            b, _ = scan.next_word(b, True)
            self.assertEqual((a ^ b).bit_length()-1, 1977+scan.PERIOD*age)

    def test_reload(self):
        self.assertEqual(len(scan.replay(89, 4, (0, 2))), 4)
        self.assertEqual(scan.window(2), scan.window(4)[:2*scan.PERIOD])


if __name__ == "__main__":
    unittest.main()
