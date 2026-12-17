import unittest

from research.coupler.ray.coupler_ray import ray_counts, trace


class TestRay(unittest.TestCase):
    def test_ten_centers(self):
        self.assertEqual(ray_counts(), [1, 1, 1, 1, 1, 1, 1, 2, 3, 4, 4, 16, 0])

    def test_nine_centers(self):
        for backend in ("auto", "python"):
            self.assertEqual(trace(0x25b6, backend)[1:], (39, "1011010011"))
            self.assertEqual(trace(0x25f6, backend)[1:], (None, "0010101100"))
            self.assertEqual(trace(0x25b6, backend, edit=True)[1:], (None, "0100101100"))
