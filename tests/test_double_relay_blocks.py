import unittest

from research.double_relay.blocks.double_relay_blocks import clock, commands, install, online, replay, width
from research.double_relay.fold.double_relay_fold import State, dispatch, step, tape
from research.general.orbits.orbits import sample


class BlocksTests(unittest.TestCase):
    def test_online_program(self):
        for w in (1, 2, 3):
            dates = set()
            for y in range(1 << (w+1)):
                m = install(y, w)
                t = replay(m)
                dates.add(t.date)
                self.assertEqual(m.geometry.capacity, width(w))
                self.assertEqual(len(t.samples), len(list(clock(w))))
                self.assertEqual(len(t.reports), len(tape(0, y)))
                state = State("first", 0, y)
                tick = -13
                for report in t.reports:
                    self.assertGreaterEqual(report.tick, tick+13)
                    self.assertEqual(report.tick % 13, 0)
                    tick = report.tick
                    self.assertEqual(report[1:], dispatch(state))
                    state = step(state)
                halt = y.bit_count() % 2
                self.assertEqual(state, State("halt" if halt else "spin", 0, 0))
                self.assertEqual(t.temporal, t.date if halt else None)
                self.assertEqual(t.spatial, t.temporal)
                self.assertEqual(t.missing, t.date+1 if halt else None)
                self.assertEqual(len(t.writes), w)
                for i, d in enumerate(t.writes):
                    b = (y >> (i+1)) & 1
                    incoming = (y % (2 << i)).bit_count() % 2
                    self.assertEqual((d.before, d.incoming, d.sign, d.sent),
                                     (b, incoming, b ^ incoming, b ^ incoming))
            self.assertEqual(len(dates), 1)

    def test_layout_copies(self):
        for w in range(1, 7):
            slots = list(clock(w))
            self.assertEqual(sum(s.duration for s in slots), width(w))
            self.assertEqual(sum(s.role == "header" for s in slots), w*w)
            zero = commands([0]*w)
            self.assertEqual(len(zero), width(w))
            seen = set()
            for i in range(w):
                one = commands([0]*i+[1]+[0]*(w-i-1))
                changed = {j for j, (a, b) in enumerate(zip(zero, one)) if a != b}
                self.assertEqual(len(changed), 4*i+3)
                self.assertFalse(seen & changed)
                seen.update(changed)
            expected = {s.digit+j for s in slots if s.role == "header" for j in (0, 1)}
            expected.update(s.digit+3 for s in slots if s.role == "bias")
            self.assertEqual(seen, expected)

    def test_strictly_online(self):
        m = install(13)
        t = replay(m)
        slots = tuple(clock(3))
        requests = [s.request(m.geometry) for s in slots]
        _, result = sample(m.row, requests, "python")
        self.assertEqual(t.samples, tuple(map(int, result)))
        seen = []

        def incoming():
            for slot, v in zip(slots, t.samples):
                seen.append(slot)
                yield v

        for r, expected in zip(online(3, incoming()), t.reports, strict=True):
            self.assertEqual(r, expected)
            self.assertLessEqual(13*seen[-1].digit, r.tick)
            self.assertLess(r.tick, 13*(seen[-1].digit+seen[-1].duration))

    def test_intervention(self):
        for y in (0, 13):
            m = install(y, 3)
            t = replay(m)
            self.assertEqual(t.date, 21763)
            self.assertEqual([(d.site, d.tick) for d in t.writes],
                             [(10875, 312), (10533, 806), (10362, 1053)])
            headers = [j for j, s in enumerate(clock(3)) if s.role == "header"]
            for i, d in enumerate(t.writes):
                v = replay(m, edits=(i,))
                self.assertEqual(v.edits, ((d.tick+24, d.site+2),))
                self.assertEqual(t.column[:d.tick+25], v.column[:d.tick+25])
                for k in headers:
                    self.assertEqual(t.samples[k], v.samples[k])
                for j, (a, b) in enumerate(zip(t.writes, v.writes)):
                    self.assertEqual(a.before, b.before)
                    self.assertEqual(a.sent ^ b.sent, int(j >= i))
                    self.assertEqual(a.incoming ^ b.incoming, int(j > i))
                self.assertEqual(v.temporal, None if t.temporal else t.date)

    def test_independent_raw_samples(self):
        m = install(6)
        for edits in ((), (0,), (1,), (0, 1)):
            t = replay(m, edits=edits)
            observations = {(i, 2, 1): v for i, v in enumerate(t.column)}
            for d in t.writes:
                j, k = d.site, d.tick
                observations[k, j, 1] = str(d.before)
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
        m = install(0, 1)
        for edits in ((0, 0), (1,), (-1,)):
            with self.assertRaises(ValueError):
                replay(m, edits=edits)
        for samples in ([], [2], [0]*8):
            with self.assertRaises(ValueError):
                list(online(1, samples))


if __name__ == "__main__":
    unittest.main()
