import unittest

from research.compass_queue.flare_late_swap import compass_queue_flare_late_swap as swap


class Swap(unittest.TestCase):
    def test_full_patch(self):
        x, y = swap.encode("0"), swap.encode("1")
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual((x.start, len(x.data), len(x.left), x.right), (-15579, 15660, 143, "0"))
        self.assertEqual([x.start+i for i, (a, b) in enumerate(
            zip(x.data, y.data, strict=True)) if a != b], [76])

    def test_both_commands(self):
        for backend in ("auto", "python"):
            self.assertEqual(swap.replay(backend=backend)[1:], ("1", 114, 49, 499))
            self.assertEqual(swap.replay(edit=True, backend=backend)[1:], ("0", 146, 429, None))

    def test_silent(self):
        for word in ("", "0"):
            self.assertEqual(swap.replay(word)[1:], (None, None, 429, None))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            swap.encode("01")
        with self.assertRaises(ValueError):
            swap.replay("", edit=True)
