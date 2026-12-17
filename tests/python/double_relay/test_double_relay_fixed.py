import itertools
import unittest

from research.double_relay.fixed.double_relay_fixed import (State, assign, choose, commands, install, opening, replay,
                                slots, split, width)
from research.double_relay.fold.double_relay_fold import step
from research.general.orbits.orbits import sample


class FixedTests(unittest.TestCase):
    def test_binary_program_and_uniform_clock(self):
        for w in (1, 2, 3):
            dates = set()
            for y in range(1 << (w+1)):
                m = install(y, w)
                t = replay(m)
                dates.add(t.date)
                self.assertEqual(m.geometry.capacity, width(w))
                self.assertEqual(len(t.writes), w)
                self.assertEqual(t.points[0].state, State("first", 0, y))
                for s, v in zip(t.points, t.points[1:]):
                    self.assertEqual(step(s.state), v.state)
                halt = y.bit_count() % 2
                self.assertEqual(t.temporal, t.date if halt else None)
                self.assertEqual(t.spatial, t.temporal)
                self.assertEqual(t.missing, t.date+1 if halt else None)
                self.assertEqual(t.points[-1].state, State("halt" if halt else "spin", 0, 0))
                alive = True
                for j, d in enumerate(t.writes):
                    self.assertEqual((d.input, d.incoming, d.sign, d.sent),
                                     ((y >> (j+1)) & 1, (y % (2 << j)).bit_count() % 2,
                                      (y % (4 << j)).bit_count() % 2,
                                      (y % (4 << j)).bit_count() % 2))
                    self.assertEqual((d.amount, d.active), (y >> (j+2), alive))
                    alive &= bool(d.amount)
            self.assertEqual(len(dates), 1)

    def test_separate_input_fields(self):
        for a, y, rank in ((1, 2, 0), (1, 5, 1), (2, 2, 0), (0, 4, 1), (1, 8, 2)):
            m = split(a, y, rank)
            t = replay(m, rank=rank)
            self.assertEqual(t.points[0].state, State("first", a << rank, y))
            for s, v in zip(t.points, t.points[1:]):
                self.assertEqual(step(s.state), v.state)
            self.assertEqual(t.temporal is not None, bool((a.bit_count()+y.bit_count()) % 2))
            self.assertEqual(t.writes[0].amount, (a << rank)+y//4)

    def test_raw_opening_vector_and_separation(self):
        w = 3
        installed = {}
        for raw in itertools.product((0, 1), repeat=w):
            b = choose(raw)
            self.assertNotIn(b, installed)
            m = assign(1, raw)
            self.assertEqual(opening(m), (1, raw))
            installed[b] = m
        for (bs, m), (cs, n) in itertools.combinations(installed.items(), 2):
            i = next(i for i in range(w) if bs[i] != cs[i])
            pos = tuple(slots(m.geometry))[i].initial
            self.assertEqual(m.row.data[pos+1-m.row.start:], n.row.data[pos+1-n.row.start:])
            self.assertNotEqual(m.row[pos], n.row[pos])
            changes = [j for j, (a, b) in enumerate(zip(commands(bs), commands(cs))) if a != b]
            self.assertEqual(changes, [s.opening for j, s in enumerate(slots(m.geometry))
                                       if bs[j] != cs[j]])

    def test_all_slots_after_higher_bits_run_out(self):
        for y in (0, 13):
            m = install(y, 3)
            t = replay(m)
            self.assertEqual(t.date, 13898)
            self.assertEqual([(s.site, s.tick) for s in slots(m.geometry)],
                             [(6914, 234), (6689, 559), (6599, 689)])
            for i, d in enumerate(t.writes):
                v = replay(m, edits=(i,))
                self.assertEqual(v.edits, (d.slot.edit,))
                self.assertEqual(t.column[:d.slot.tick+25], v.column[:d.slot.tick+25])
                for j, (a, b) in enumerate(zip(t.writes, v.writes)):
                    self.assertEqual((a.input, a.amount), (b.input, b.amount))
                    self.assertEqual(a.sent ^ b.sent, int(j >= i))
                    self.assertEqual(a.incoming ^ b.incoming, int(j > i))
                self.assertEqual(v.temporal, None if t.temporal else t.date)

    def test_independent_same_site_writes(self):
        m = install(6, 2)
        for edits in ((), (0,), (1,), (0, 1)):
            t = replay(m, edits=edits)
            observations = {(i, 2, 1): v for i, v in enumerate(t.column)}
            for d in t.writes:
                j, k = d.slot.site, d.slot.tick
                observations[k, j, 1] = str(d.input)
                observations[k, j+18, 1] = str(d.incoming)
                observations[k+24, j+2, 1] = str(d.sign)
                observations[k+26, j, 1] = str(d.sent)
            keys = sorted(observations)
            _, result = sample(m.row, keys, "python", flips=t.edits)
            self.assertEqual(result, [observations[k] for k in keys])

    def test_invalid(self):
        for args in ((-1, 1), (1, 0), (16, 3)):
            with self.assertRaises(ValueError):
                install(*args)
        with self.assertRaises(ValueError):
            split(1, 8, 1)
        m = install(0, 1)
        for edits in ((0, 0), (1,), (-1,)):
            with self.assertRaises(ValueError):
                replay(m, edits=edits)


if __name__ == "__main__":
    unittest.main()
