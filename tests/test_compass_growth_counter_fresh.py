import unittest

from research.compass_growth.counter_fresh.compass_growth_counter_fresh import Config, advance, level, replay, round_from, step
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class TestCompassGrowthCounterFresh(unittest.TestCase):
    def test_complete_first_round(self):
        a = replay(0, 0)
        self.assertEqual((a.period, a.start, a.ray, a.auxiliary), (1024, 5132, -27, -29))
        self.assertEqual([e.tick for e in a.events], [0, 1, 1023, 1024, 1025])
        self.assertEqual(a.lag, 2)
        self.assertEqual(a.target, 2)
        self.assertEqual(a.next_power, 12332)
        c = Config("putX", 0, 0)
        for e in a.events:
            self.assertEqual(c, e.config)
            self.assertEqual(e.direction ^ e.flag, e.written)
            c = step(c)
        self.assertEqual(c, a.successor)
        self.assertEqual(a.post.start, -12318)
        self.assertEqual(a.post[a.auxiliary], 0)
        self.assertEqual(a.post[a.post.start], 1)
        self.assertEqual(a.post[0], 1)

    def test_both_calibration_scans(self):
        for bits in ("1", "10", "11", "101", "111"):
            z = Row(bits, 1-len(bits))
            a = round_from(z, 1, 3)
            for t, ray in ((a.period, a.ray), (2*a.period, a.auxiliary)):
                word = advance(int(bits[::-1], 2), t)
                current = Row(f"{word:b}"[::-1], z.start-2*t)
                self.assertEqual(current[ray], 1)
                self.assertTrue(all(not current[i] for i in range(ray+1, z.start)))
            self.assertEqual(a.events[0].config, Config("correct", 0, 0))
            self.assertEqual(a.successor, Config("correct", 0, 1))
            self.assertEqual(a.next_power, level(2)-a.post.start)

    def test_only_one_changed_site(self):
        a, b = replay(0, 0), replay(0, 0, flip=True)
        self.assertEqual(a.seed, b.seed)
        self.assertEqual(a.events, b.events)
        self.assertEqual((a.post.start, len(a.post.data)), (b.post.start, len(b.post.data)))
        sites = [i+a.post.start for i, (x, y) in enumerate(zip(a.post.data, b.post.data))
                 if x != y]
        self.assertEqual(sites, [a.auxiliary])
        self.assertEqual(a.successor, Config("correct", 0, 1))
        self.assertEqual(b.successor, Config("testY", 0, 1))
        self.assertEqual((a.target, b.target), (2, 1))

    def check_full_cone(self, backend):
        a = replay(0, 0)
        t = a.events[-1].tick+a.lag
        windows = [(a.start, a.start+a.seed.start, len(a.seed.data)),
                   (a.start+t, a.start+t+a.post.start, len(a.post.data))]
        name, words = sample(Row("1"), windows, backend)
        self.assertEqual(words, [a.seed.data, a.post.data])
        _, (word,) = sample(a.seed, [(t, t+a.post.start, len(a.post.data))], backend)
        self.assertEqual(word, a.post.data)
        return name

    def test_ordinary_light_cone(self):
        self.assertEqual(self.check_full_cone("python"), "python")

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        self.assertNotEqual(self.check_full_cone("auto"), "python")

    def test_invalid(self):
        for call in (lambda: replay(-1, 0), lambda: replay(0, -1),
                     lambda: round_from(Row("1"), 0, 0),
                     lambda: round_from(Row("1"), 1, 4),
                     lambda: round_from(Row("01"), 1, 1),
                     lambda: round_from(Row("11"), 1, 1)):
            with self.assertRaises(ValueError):
                call()
