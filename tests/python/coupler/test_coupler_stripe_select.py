import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select import (
    block, prepare, replay, word,
)
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class SelectTests(unittest.TestCase):
    def test_raw_addresses(self):
        for p, q, b, new in product(range(2), repeat=4):
            pair = (p, q)
            cells = word(block(pair, new), 11)
            self.assertEqual(cells, f"{q^new}1{p}{p}0{q}{q}0111")
            _, (event,) = replay([pair], b, fresh=new, backend="python", tail="0101101")
            self.assertEqual(event, (64, b, p, q, p^b, q^(1-b), (p if b else q)^new))

    def test_literal_suffix(self):
        # Spare cells are arbitrary, even on a nonzero eastern continuation.
        spare = "101"
        d = 2**(len(spare)+11)
        record = word(block((0, 1)), 2*d)
        for b in (0, 1):
            x = Row(spare+record+str(b)+"1"+"011100")
            times = [d-6, d-5, d]
            _, frames = sample(x, [(t, t, len(spare)+12) for t in times], "auto")
            self.assertEqual(frames[0][-1], "0")
            self.assertEqual(frames[1][-2:], f"{1-b}1")
            self.assertEqual(frames[2][:len(spare)], spare)
            self.assertEqual(frames[2][len(spare):][:7], f"{b}1{b}{b}0{b}{b}")

    def test_incoming_data_survives(self):
        pairs = [(1, 0), (0, 0), (1, 1), (0, 1), (1, 0)]
        _, events = replay(pairs, 1, backend="python")
        self.assertEqual([z[-1] for z in events], [0, 1, 0, 0, 1])
        for previous, current in zip(events, events[1:]):
            self.assertEqual(current[1], previous[4] if previous[1] else previous[5])
        self.assertEqual(prepare(pairs)[-128:], word(block(pairs[0]), 128))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for all controls")
    def test_two_successive_contacts(self):
        for p, q, a, c, b, new in product(range(2), repeat=6):
            _, (one, two) = replay([(p, q), (a, c)], b, fresh=new)
            self.assertEqual(two[1], one[-1])
            self.assertEqual(two[4:6], (a^one[-1], c^(1-one[-1])))

    def test_validation(self):
        with self.assertRaises(ValueError):
            prepare([])
        with self.assertRaises(ValueError):
            prepare([(1, 1)], 66)
