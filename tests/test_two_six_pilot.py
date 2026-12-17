import itertools
from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State, advance
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_six.overview.two_six import initial, step
from research.two_six.log.two_six_log import LimitError, Record, Stream, encode, support, symbols
from research.two_six.pilot.two_six_pilot import (cone, inspect, install, observe, projected, recover,
                           replay)


class SixPilotTest(TestCase):
    def test_same_width_and_bounded_boot(self):
        c = State(0, 0, 0)
        for p, bits in (((("halt",),), "1011011010010111111001110110110110111"),
                        ((("incX", 0),), "1011011110010111101000110100110101111")):
            row, t = install(p, c)
            self.assertEqual((row.data, row.start, t), (bits, -22, 8174))
            expected = encode(p, initial(p, c))
            s = Stream(row)
            self.assertEqual(s.orbit.word(t, len(expected)), expected)
            self.assertEqual((row.start, len(row.data)), (-22, 37))
            # Independent packed Rule 30, sampled at every addressed position.
            m = (1 << len(bits))-1
            x = advance(int(bits, 2), t, m)
            self.assertEqual(tuple((x >> s.orbit.distance(i)) & 1
                                   for i in range(len(expected))), expected)

    def test_all_phases_of_one_pilot(self):
        p, c = (("decX", 0, 1), ("halt",)), State(0, 0, 0)
        row, boot = install(p, c, False)
        s = Stream(row, p)
        self.assertEqual(boot, 499)
        expected = Record(*initial(p, c))
        phases = set()
        for t in range(512):
            orbit = projected(s.orbit, t)
            self.assertEqual(recover(orbit, p), (p, 0, expected))
            phases.add(orbit.word(0, 9))
        self.assertEqual(len(phases), 512)
        self.assertEqual(recover(projected(s.orbit, (1 << 124)+173), p), (p, 0, expected))

    def test_single_support_without_root_replay(self):
        c = State(0, 0, 0)
        for p, decision in (((("halt",),), True), ((("incX", 0),), False)):
            row, t = install(p, c)
            word = support(row, t, "python")
            self.assertEqual(len(word), 16385)
            # Prevent observer access to the encoder, source simulator or full replay.
            with patch("research.two_six.pilot.two_six_pilot.install", side_effect=AssertionError), \
                    patch("research.two_six.pilot.two_six_pilot.initial", side_effect=AssertionError), \
                    patch("research.two_six.log.two_six_log.support", side_effect=AssertionError), \
                    patch.object(State, "step", side_effect=AssertionError):
                self.assertEqual(observe(word), decision)
            # The result uses the pilot, not all of the filler on the left.
            changed = word[:-2]+str(1-int(word[-2]))+"1"
            self.assertEqual(observe(changed), decision)

    def test_physical_decrement_and_rephased_increments(self):
        for axis in ("X", "Y"):
            p = (("dec"+axis, 0, 1), ("halt",))
            c = State(0, 0, 0)
            visits = list(replay(p, c, 1, False))
            self.assertEqual(visits, [(499, c, None), (937907, State(1, 0, 0), (1, 0))])
            up = (("inc"+axis, 0),)
            a, b = replay(up, c, 1)
            self.assertEqual(a, (8174, c, None))
            self.assertEqual(b[1:], (c.step(up), None))
            row, t = install(up, c)
            stream = Stream(row)
            self.assertEqual(inspect(projected(stream.orbit, t)), None)

    def test_cone_skips_high_digits_and_is_sharp(self):
        p = (("decX", 0, 1), ("halt",))
        for x in range(12):
            root = Record(*initial(p, State(0, x, 2)))
            z = root
            word, starts = [], []
            for _ in range(x+2):
                starts.append(len(word)+z[0]+1)
                word.extend(symbols(z))
                z = step(p, z)
            word.append(7)
            touched = set()

            def at(i):
                touched.add(i)
                return word[i]

            need = cone(p, root, at, len(word))
            self.assertEqual(need, tuple(range(x+1, -1, -1)))
            for j, start in enumerate(starts):
                # The first digit may also be used to delimit a short label.
                skipped = range(start+max(1, need[j]), start+len(root.digits)+j)
                self.assertTrue(touched.isdisjoint(skipped))
                for index in skipped:
                    word[index] = 7
            self.assertEqual(cone(p, root, word.__getitem__, len(word)), need)
            word[starts[0]] ^= 1
            self.assertIsNone(cone(p, root, word.__getitem__, len(word)))

    def test_sparse_sound_on_forged_rows(self):
        # X is zero, so the path must go to a nonhalting self-loop.
        p = (("decX", 2, 1), ("incY", 1), ("halt",))
        root = Record(*initial(p, State(0, 0, 0)))
        for digits in itertools.product(range(8), repeat=3):
            ds = (6, digits[0], 6, 6, 6, digits[1], digits[2], 7)
            self.assertIsNone(cone(p, root, lambda i: ds[i] if i < len(ds) else 7, len(ds)))

    def test_equal_width_pilot_obstruction(self):
        p = (("decX", 1, 2), ("decY", 0, 3), ("halt",), ("incX", 3))
        for k in range(18):
            a = initial(p, State(0, k, k+1))
            b = initial(p, State(0, k+1, k))
            self.assertEqual(len(a[1]), len(b[1]))
            self.assertEqual(a[1][:k], b[1][:k])
            self.assertNotEqual(a[1][k], b[1][k])
            for _ in range(2*k+2):
                a, b = step(p, a), step(p, b)
            self.assertEqual((a[0], b[0]), (2, 3))

    def test_limits(self):
        with self.assertRaises(LimitError):
            install((("incX", 0),), State(0, 3, 3))
        with self.assertRaises(ValueError):
            projected(Orbit(), -1)
        for bad in ("", "0", "010", "xyz"):
            self.assertFalse(observe(bad))
