from itertools import product
import unittest

from research.general.addressing.addressed import Selector, check, computed, replay
from research.general.packets.relay import evolve


def scalar(layout, flip):
    left = -48*layout.delay-30
    last = 90 if layout.fixed else 24*len(layout.bits)+4
    row = {i: int(i % 4 != 3) for i in range(left, last+1)}
    row[left] = layout.c
    row[left+6] = layout.a
    for i, bit in enumerate(layout.bits + "0"):
        row[24*i] = int(bit)
    for t in range(layout.end+1):
        if flip and t == 4:
            row[left+t] ^= 1
        yield row
        row = {
            i: row.get(i-1, 0) ^ (row.get(i, 0) | row.get(i+1, 0))
            for i in range(min(row)-1, max(row)+2)
        }


class RouteTest(unittest.TestCase):
    def test_priority_words(self):
        for n in range(7):
            for word in product("01", repeat=n):
                for c, a in product((0, 1), repeat=2):
                    check(Selector(c, a, "".join(word), 1))

    def test_scalar(self):
        for spec in [Selector(1, 0, "1", fixed=True), Selector(1, 0, "0", fixed=True),
                     Selector(0, 1, "10110", 2), Selector(1, 0, "11111", 2)]:
            for flip in (False, True):
                rows = list(scalar(spec, flip))
                for event in replay(spec, flip):
                    actual = "".join(str(rows[event.tick][event.site+i]) for i in range(len(event.raw)))
                    self.assertEqual(event.raw, actual)

    def test_each_bit_changes_one_cell(self):
        zero = Selector(0, 0, "0", fixed=True)
        for c, a, s, shift in [(1, 0, 0, 0), (0, 1, 0, 6), (0, 0, 1, -zero.j)]:
            trial = Selector(c, a, str(s), fixed=True)
            self.assertEqual(trial.seed() ^ zero.seed(), 1 << shift)
        initial = Selector(0, 0, "00000")
        for i in range(5):
            trial = Selector(0, 0, "0"*i+"1"+"0"*(4-i))
            self.assertEqual(trial.seed() ^ initial.seed(), 1 << (24*i-initial.j))

    def test_fixed_time_without_selector_decode(self):
        for delay in (3, 4, 9, 70):
            for c, a, s in product((0, 1), repeat=3):
                layout = Selector(c, a, str(s), delay, fixed=True)
                expected = (c ^ a) if s else 1 ^ c
                self.assertEqual(evolve(layout.seed(), 32*delay+36) & 1, expected)
                check(layout)
                check(layout, flip=True)

    def test_internal_selection(self):
        for u, v in product((0, 1), repeat=2):
            events = list(computed(u, v))
            result = (1 ^ u) & v
            self.assertEqual(events[0].raw, str(result))
            self.assertEqual(events[-2].tick, 63 + 16*result)
            self.assertEqual(events[-2].raw[0], str(result))
            self.assertEqual(events[-1].raw, str(result))
            self.assertEqual(list(computed(u, v, True))[-1].raw, str(1 ^ result))

    def test_bounds(self):
        for args in [(0, 0, "x"), (1, 0, "1", 0), (1, 1, "11", 3, True), (1, 1, "0", 2, True)]:
            with self.assertRaises(ValueError):
                Selector(*args)


if __name__ == "__main__":
    unittest.main()
