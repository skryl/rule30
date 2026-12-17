from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State, advance
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_six.overview.two_six import initial
from research.two_six.log.two_six_log import LimitError, Stream, bits, encode
from research.two_six.rail.two_six_rail import (Checkpoint, LaneReader, announce, install, lane, observe,
                          replay, window)


class SixRailTest(TestCase):
    def test_packed_lean_patches(self):
        # Full #eval outputs of Rail.Packed.patch (Log.input p ⟨0,0,0⟩).
        rows = [
            ((("halt",),), "0000000000000000000101010010000101100000110000000001"),
            ((("decX", 0, 1), ("halt",)),
             "0000000000000000000000000000000110110000001101000110001000110010100000000001"),
            ((("decY", 0, 1), ("halt",)),
             "0000000000000000000000000001011010000010100101010000010000100010100000000001"),
        ]
        for table, expected in rows:
            key = encode(table, initial(table, State(0, 0, 0)))
            self.assertEqual(lane(key).data, expected)

    def test_invariant_at_every_small_phase(self):
        for key in ((0, 1, 1), (1, 0, 0)):
            row = lane(key)
            length = 10+3*len(key)
            self.assertEqual(len(row.data), length+3)
            x = int(row.data, 2)
            mask = (1 << length)-1
            for t in range(64*4**len(key)):
                v = format(x & mask, f"0{length}b")[::-1]
                reader = LaneReader(v)
                self.assertEqual((t+reader.time) % 64, 0)
                self.assertEqual(tuple(reader.bit() for _ in key), key)
                self.assertLess(reader.latest, 64*4**len(key))
                self.assertLessEqual(reader.position, length)
                x = advance(x, 1, mask)

    def test_first_boot_and_repeat(self):
        table, c = (("halt",),), State(0, 0, 0)
        row, t = install(table, c)
        self.assertEqual((row.start, len(row.data), t), (-37, 52, 3947))
        key = encode(table, initial(table, c))
        width = 10+3*len(key)
        s = Stream(row)
        self.assertEqual(s.orbit.word(t, len(key)), key)
        self.assertFalse(any(s.orbit.word(u, len(key)) == key for u in range(t)))
        for u in (t, t+8192, t+7*8192):
            v = window(s.orbit, u, width)
            self.assertTrue(observe(v))
            self.assertTrue(observe(v+"1000011010"))
            for k in range(width):
                self.assertFalse(observe(v[:k]))

    def test_all_arithmetic_modes(self):
        c = State(0, 0, 0)
        for op, t, u in (("incX", 1161, 190601), ("incY", 1697, 4274849),
                         ("decX", 2357, 433461), ("decY", 2061, 2520077)):
            p = ((op, 0),) if op.startswith("inc") else ((op, 0, 0),)
            a, b = replay(p, c, 1)
            self.assertEqual((a.time, b.time), (t, u))
            self.assertEqual((a.demand, b.demand), (None, None))
            self.assertEqual(b.state, c.step(p))

    def test_early_stored_branch(self):
        p, c = (("decY", 0, 1), ("halt",)), State(0, 0, 0)
        row, t = install(p, c)
        self.assertEqual((row.start, len(row.data), t), (-61, 76, 1972606))
        s = Stream(row)
        with patch.object(State, "step", side_effect=AssertionError), \
                patch.object(Stream, "dispatch", side_effect=AssertionError):
            show = announce(s, t)
        self.assertEqual(show, (3283326, 1, 18, (6, 6), 1 << 24))
        for u in range(t, show.time, 1 << show.start):
            self.assertNotEqual(s.orbit.word(u, 24)[18:], bits(show.letters))
        self.assertEqual(s.orbit.word(show.time, 24)[18:], bits(show.letters))
        v = window(s.orbit, show.time, 73)
        with patch("research.two_six.rail.two_six_rail.install", side_effect=AssertionError), \
                patch("research.two_six.rail.two_six_rail.initial", side_effect=AssertionError), \
                patch("research.two_six.rail.two_six_rail.advance", side_effect=AssertionError):
            self.assertEqual(LaneReader(v).inspect(), (1, 0))
        self.assertFalse(observe(v[:-1]))
        self.assertFalse(observe(window(s.orbit, t, 73)))
        self.assertEqual(list(replay(p, c, 1))[-1],
                         Checkpoint(show.time, c.step(p), 73, 1 << 24, (1, 0)))

    def test_partial_windows_of_nonhalting_orbit(self):
        p, c = (("incX", 0),), State(0, 0, 0)
        row, t = install(p, c)
        s = Stream(row)
        for u in (0, 1, 37, t-1, t, t+1, 10007):
            v = window(s.orbit, u, 52)
            self.assertEqual(LaneReader(v).recover(), (p, 4, initial(p, c)))
            for j in range(46, 53):
                self.assertFalse(observe(v[:j]))

    def test_limits(self):
        with self.assertRaises(LimitError):
            install((("incX", 0),), State(0, 5, 0))
        with self.assertRaises(ValueError):
            window(Orbit(), -1, 5)
        for bad in ("", "0000000000", "1", "111111111x"):
            self.assertFalse(observe(bad))
