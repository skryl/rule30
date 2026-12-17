import unittest
from unittest.mock import patch

from research.two_ray.overview import two_ray as ray
from research.two_ray.overview import two_ray_stream as stream


class Chronological(unittest.TestCase):
    def test_live_addresses_and_ticks(self):
        reader = stream.Marker()
        path = list(stream.replay(ray.EXAMPLE, ray.State(0, 2, 1), 9, reader))
        self.assertEqual(path[-1], (284385341, ray.State(3, 0, 2), None))
        self.assertEqual(reader.reads, 709)
        self.assertEqual(reader.last, path[-1][0])
        with self.assertRaises(ValueError):
            reader(2, 0)

    def test_only_the_fixed_header_is_preaddressed(self):
        table = (("incY", 0),)
        initial = ray.State(0, 0, 0)
        t = ray.sync(0, ray.code(table, initial))
        reader = stream.Marker()
        # The observer can consult ten header distances. It must discover
        # the more distant data sites, including both terminating zeros.
        with patch.object(stream, "distances", side_effect=lambda n:
                          ray.distances(n) if n == 10 else self.fail("unexpected table lookup")):
            runs = stream.observe(table, t, reader)
            for j in range(5):
                t, pc, _ = next(runs)
                self.assertEqual(pc, 0)
                self.assertEqual(t, reader.last-14)
        expected = ray.code(table, ray.State(0, 0, 4))
        self.assertEqual(ray.raw(ray.snapshot(t, len(expected)), len(expected)), expected)

    def test_schedule_formula(self):
        for axis in ("X", "Y"):
            program = (("dec"+axis, 2, 1), ("inc"+axis, 0), ("halt",))
            for start in (ray.State(0, 0, 0), ray.State(0, 1, 1), ray.State(0, 2, 2)):
                visits = list(stream.replay(program, start, 5))
                self.assertEqual(visits[-1][1].pc, 2)
                for (t, state, _), (u, result, _) in zip(visits, visits[1:]):
                    self.assertEqual(state.step(program), result)
                    output = ray.code(program, result)
                    n = len(output)
                    d = ray.distances(n+3)[-1]
                    self.assertEqual(u, (16 << n)*(1+d)+ray.sync(t+1, output))

    def test_period_backend(self):
        reads = stream.Marker()
        r = 1
        for t in range(80):
            for j in (0, 1, 4, 7, 9, 15, 18):
                self.assertEqual(reads(t, j), (r >> j) & 1)
            r ^= (r << 1) | (r << 2)
