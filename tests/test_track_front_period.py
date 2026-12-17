"""Independently check the record count and the long open-border example."""

import unittest
from itertools import product
from pathlib import Path

from research.compass_queue.flare.compass_queue_flare import bit
from research.coupler.wicket.coupler_wicket import mounted
from research.general.orbits.orbits import sample


def room(p):
    full, restricted = 1, 1
    for _ in range(p):
        full, restricted = 2*full+restricted, full+restricted
    return full, restricted


def rank(word):
    value = 0
    for n, digit in enumerate(reversed(word)):
        full, restricted = room(n)
        value += (0, full, full+restricted)[digit]
    return value


class PeriodTests(unittest.TestCase):
    def test_codes(self):
        for p in range(9):
            words = [w for w in product(range(3), repeat=p)
                     if (1, 2) not in zip(w, w[1:])]
            self.assertEqual(list(map(rank, words)), list(range(room(p)[0])))
            self.assertEqual(sum(w[:1] != (2,) for w in words), room(p)[1])

    def test_reconstruction(self):
        source = Path(__file__).resolve().parents[1]/"Rule30"/"CouplerCompactWitness.lean"
        rows = [int(line.split("=>")[1], 16) for line in source.read_text().splitlines()
                if line.startswith("  | ") and "=> 0x" in line]
        patch = f"{rows[0]:0199b}"[::-1][:198]
        x = mounted(patch[4:])
        _, samples = sample(x, [(t, x.start-144, 144+198-t) for t in range(23)])
        for t, value in enumerate(samples):
            self.assertEqual(value[:144], "".join(bit(2+i+39*t) for i in range(-144, 0)))
            self.assertEqual(value[144:], f"{rows[t]:0199b}"[::-1][:198-t])
        self.assertEqual(len(rows), 23)
        self.assertEqual(rows[0], rows[-1])

        def at(t, i):
            return int(bit(2+i+39*t)) if i < 0 else rows[t] >> i & 1

        records = set()
        for i in range(-143, 197):
            record = [0 if at(t, i) else 2-at(t, i+1) for t in range(22)]
            for t, digit in enumerate(record):
                nxt = record[(t+1) % 22]
                self.assertNotEqual((digit, nxt), (1, 2))
                self.assertEqual((nxt == 0) ^ (digit != 2), at(t, i-1))
            self.assertLess(rank(record), room(22)[0])
            records.add(rank(record))
        self.assertEqual(len(records), 198+142)
