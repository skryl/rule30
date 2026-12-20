import unittest

from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_flow_aligned as branch


class AlignedTest(unittest.TestCase):
    def test_template(self):
        word = branch.selector()
        self.assertEqual(len(word), 676)
        self.assertEqual(
            int(word[::-1], 2),
            0xF8A3E28F8A3E28F8BC62EA3E2EA3D459CEB92A6C7A6B9ACB2A25DF664A53B95BA50E553D0660F7C7C62572624EE8BC39B5AEB042F2EA3CEEF7E9C5F7A9AE696400FD595058AF00E41F8A3E2EA3E28F8A3E28F8BA8,
        )
        with self.assertRaises(ValueError):
            branch.seed(5, 1)

    def test_unchanged_count_feeds_decrement_or_reload(self):
        for i in range(5):
            low, high = (branch.seed(i, b) for b in (0, 1))
            delta = [j+low.start for j, (a, b) in enumerate(zip(low.data, high.data))
                     if a != b]
            self.assertEqual(delta, [-branch.port(i)-985])
            self.assertEqual(low.start, -6010-56*i)
            for b, row in enumerate((low, high)):
                _, before, after, zero = branch.read(row, i)
                target = i-1 if i else b
                self.assertEqual(before, (i, int(i == 0)))
                self.assertEqual(after, (target, int(i != 0)))
                self.assertEqual(zero, int(target == 0))


if __name__ == "__main__":
    unittest.main()
