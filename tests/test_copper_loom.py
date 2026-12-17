from itertools import product
from unittest import TestCase

from research.compass_queue.flare.compass_queue_flare import bit
from research.copper.loom.copper_loom import (base, encode, field, left_sites, measure, replay,
                         right_sites, source, station, stream)
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import tree
from research.general.orbits.orbits import first, sample


class TestLoom(TestCase):
    def test_separation(self):
        for i, j in product(range(3), repeat=2):
            sizes = len(tree(2*i)), len(tree(2*j))
            self.assertEqual(measure(stream(i, j)), sizes)
            self.assertEqual(sizes, (5**(2*i+1)-1, 5**(2*j+1)-1))

    def test_masks(self):
        for k, m in product(range(1, 5), repeat=2):
            row = field(k, m)
            delta = {i for i in range(-143, len(row.data)+143)
                     if str(row[i]) != bit(38+i)}
            self.assertEqual(delta, set(left_sites(k)+right_sites(m)))
            self.assertEqual(len(delta), 4)
        self.assertEqual(encode(stream(0, 0)), field(station(4), station(4)))

    def test_physical_gate(self):
        for k, m in product(range(1, 4), repeat=2):
            row = field(k, m)
            flip = 10, base(min(k, m))+10
            end = 50+572*min(k, m)
            self.assertEqual(sample(row, [(*flip, 1)], "python")[1], [str(int(k == m))])
            for edited in (False, True):
                event = first(row, "00", end+22, "python", site=2, vertical=True,
                              flip=flip if edited else None)[1]
                self.assertEqual(event, end if (k == m) != edited else None)

    def test_source(self):
        for i, j in product(range(3), repeat=2):
            self.assertEqual(source(stream(i, j)) is not None, i == j)
        self.assertEqual(source(stream(1, 1)), 17988)

    def test_witness(self):
        r = replay(0, 0, diagnostic=True)
        self.assertEqual((r.first, r.gate, r.late, r.empty_command), (8058, "1", "01101001", 668))
        self.assertIsNone(r.early_edit)
        self.assertIsNone(r.late_edit)

    def test_negative_size(self):
        with self.assertRaises(ValueError):
            stream(-1, 0)
        with self.assertRaises(ValueError):
            field(0, 1)
