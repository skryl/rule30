from itertools import product
from unittest import TestCase

from research.double_relay.contact.double_relay_contact import SHARD, location, preview, seed, transfer
from research.double_relay.joint.double_relay_joint import Observation, STOCK
from research.general.orbits.orbits import sample


class ContactTest(TestCase):
    def test_moving_packet(self):
        word = SHARD
        for _ in range(512):
            word = (word << 2) ^ (word | word << 1)
        self.assertEqual(word % (1 << 48), SHARD)
        for x, y in product((0, 2, 9), (0, 7, 13)):
            row = seed(x, y)
            self.assertEqual(row.start, -512*x-4096*(y//4)-3)
            self.assertEqual(row.start+len(row.data), 512*x+68)
            self.assertEqual(int(row.data[-48:][::-1], 2), SHARD)
            self.assertEqual(int(row.data[-48-1024*x-20:-48-1024*x][::-1], 2), STOCK+8)

    def test_switch(self):
        for y, i in product(range(4), range(4)):
            for flip in (False, True):
                halt = (i == 3) ^ flip
                self.assertEqual(preview(3, y, i, flip=flip, backend="python"),
                                 (int(halt), (y+i+(not halt)) % 4))

    def test_reload(self):
        x, y = 5, 2
        row = seed(x, y)
        windows = [(512*i+dt, 512*i+dt-512*x-2, 2)
                   for i in range(x) for dt in (34, 512)]
        _, data = sample(row, windows, backend="python")
        self.assertEqual(data[::2], data[1::2])
        self.assertEqual([int(w, 2) for w in data[::2]], [(y+i+1) % 4 for i in range(x)])

    def test_all_steps(self):
        for x, y in ((0, 0), (0, 7), (1, 0), (3, 3), (5, 6)):
            result = transfer(x, y, backend="python")
            self.assertEqual(result.first, 512*x+2)
            for i in range(x+1):
                start = Observation(512*i, "test", x-i, y+i)
                end = Observation(512*i+2, "addY" if i < x else "halt", max(x-i-1, 0), y+i)
                self.assertEqual(result.steps[2*i:2*i+2], (start, end))

    def test_write_forks(self):
        x, y = 4, 5
        original = transfer(x, y, backend="python")
        for i, kind in product(range(x), ("low", "high")):
            result = transfer(x, y, edit=(i, kind), backend="python")
            before = 2*i+2
            self.assertEqual(result.first, original.first)
            self.assertEqual(result.steps[:before], original.steps[:before])
            base = 4*(y//4)+i
            raw = (y+i) % 4
            alt = base+((raw ^ (3 if kind == "low" else 2))-base) % 4
            for ordinary, changed in zip(original.steps[before:], result.steps[before:]):
                self.assertEqual(ordinary[:3], changed[:3])
                self.assertNotEqual(changed.y, ordinary.y)
                self.assertEqual(changed.y, ordinary.y+alt-y-i)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            seed(-1, 2)
        with self.assertRaises(ValueError):
            location(5, 5, "high")
        with self.assertRaises(ValueError):
            transfer(1, 1, edit=(0, "test"))
