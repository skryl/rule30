import itertools
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.contact.watch_head_contact import Source, armed, four, replay


class Contact(unittest.TestCase):
    def test_single(self):
        src = Source()
        self.assertEqual(src.distances(10), (1, 3, 4, 6, 7, 9, 15, 16, 24, 25))
        _, trace = replay(src, 1024)
        self.assertEqual(len(trace), 2047)
        for v in trace:
            self.assertEqual(v.old, int(v.launch % (2 << v.address) != 0))
            self.assertEqual(v.write_tick-v.read_tick, (-v.ray) % 2)

    def test_scalar_reference(self):
        _, trace = replay(Source(), 32, backend="python")
        selected = [(v.launch, v.ray, v.old, v.new) for v in trace if v.address == 2]
        self.assertEqual(selected, [(n, -4, n//4%2, 1-n//4%2) for n in range(4, 33, 4)])

    def test_armed(self):
        for i, a, data in itertools.product(range(5), (0, 1), ("", "01", "1011000")):
            _, trace = armed(Source(), i, a, data, 9, left="110001")
            self.assertEqual([v.old for v in trace], [a ^ (n & 1) for n in range(9)])
            self.assertEqual([v.new for v in trace[:-1]], [v.old for v in trace[1:]])

    def test_transfer_diagnostic(self):
        # Deliberate counterfactual. Flip one just-written raw bit to
        # verify that the later probe really depends on the crossing.
        for address in range(2, 6):
            n = 1 << address
            _, trace = replay(Source(), 2*n)
            first, second = [v for v in trace if v.address == address]
            window = [(second.read_tick, second.read_site, 1)]
            _, expected = sample(Row("1"), window)
            _, actual = sample(Row("1"), window, flip=(first.write_tick, first.write_site))
            self.assertNotEqual(expected, actual)

    def test_program(self):
        src = four()
        self.assertEqual(src.site, 2)
        self.assertEqual(src.distances(6), (4, 7, 8, 10, 13, 15))
        _, trace = replay(src, 8)
        self.assertEqual([v.ray for v in trace if v.launch == 8], [-2, -5, -6, -8])
        for key, initial in [(0, 0), (1, 1), (0x7fff, 2)]:
            replay(four(key, initial), 4)
        armed(src, 1, 0, "101001", 4, left="011")

    def test_zero(self):
        for src in (Source(), four()):
            windows = [(t, src.site-t-1, 2) for t in range(65)]
            _, pairs = sample(Row(src.data), windows)
            self.assertEqual(pairs, ["01"]*65)

    def test_invalid(self):
        for data in ("", "000", "01x"):
            with self.assertRaises(ValueError):
                Source(data)
        with self.assertRaises(ValueError):
            Source(period=0)
        with self.assertRaises(ValueError):
            Source("11").distances(1)
        with self.assertRaises(ValueError):
            replay(Source(), 0)
        with self.assertRaises(ValueError):
            armed(Source(), 0, 2, "1", 1)
