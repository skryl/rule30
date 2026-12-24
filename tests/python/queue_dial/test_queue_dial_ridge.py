import unittest

from research.general.rule30.rule30 import Program, words
from research.queue_dial.ridge.queue_dial_ridge import Chain, Trip, Visit, replay


def feed(chain, tick):
    age, phase = divmod(tick, 6)
    color = None if phase or age == 0 else ((age & -age).bit_length()-1) % 3
    chain.advance(color)


class Ridge(unittest.TestCase):
    def test_history_before_simultaneous_pulse(self):
        chain = Chain()
        for tick in range(1, 3000):
            feed(chain, tick)
            for q in range(8):
                k, r = divmod(tick-q, 6)
                if k <= 0 or r:
                    continue
                virgin, held, mark = chain.outward(q)
                previous = (k-1) >> q
                self.assertEqual(virgin, previous == 0)
                self.assertEqual(held, bool(previous & 1))
                self.assertEqual(mark, k % (4 << q) == (2 << q))

    def trip(self, start, writing, extra, end):
        chain = Chain()
        tag = Trip(writing, extra)
        for tick in range(1, 6*end+1):
            feed(chain, tick)
            if tick >= 6*start:
                self.assertEqual(tag.advance(chain), tick == 6*end, (start, tick, end))
        self.assertTrue(all(cell.temporary is None for cell in chain.cells))

    def test_all_phases_for_writes(self):
        for start in range(1, 33):
            turn = 1 << (start-1).bit_length()
            for extra in (0, 1, 2, 4):
                self.trip(start, True, extra, start+(extra+2)*turn)

    def test_zero_wait_and_eight_arrivals(self):
        for q in range(8):
            for extra in (0, 8):
                for k in (2, 6):
                    self.trip(k << q, False, extra, (k+extra+2) << q)

    def test_short_words(self):
        for w in words(2):
            _, visits, _, _ = replay(Program(("",)), w, 900, stride=31)
            self.assertEqual([v.answer for v in visits], [*w, "halt"])

    def test_generated_low_full_history(self):
        _, visits, total, used = replay(Program(("0",)), "1", 800)
        self.assertEqual(visits, [Visit(54, "1"), Visit(294, "0"), Visit(774, "halt")])
        self.assertEqual((total, used), (775, 7))

    def test_generated_bits(self):
        for rule, a, b in (("01", 2598, 3078), ("10", 1926, 2310), ("11", 2694, 3078)):
            _, visits, _, used = replay(Program((rule, "", "")), "1", 6200, stride=61)
            self.assertEqual(visits, [Visit(54, "1"), Visit(a, rule[0]),
                                      Visit(b, rule[1]), Visit(6150, "halt")])
            self.assertEqual(used, 10)
