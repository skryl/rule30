import unittest

from research.compass_bell_seven_sound.meet.compass_bell_aperture_seven_sound_meet import (
    east_field, east_width, invert, patch, replay, west_width,
)
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET


PROGRAM = Program(("10", "10", "", "10"))


class MeetTests(unittest.TestCase):
    def check(self, m, n, result, released=False):
        for k, frames in ((m, result.west), (n, result.east)):
            self.assertEqual(len(frames), 4*min(m, n)+1)
            self.assertEqual([(f.phase, f.tape) for f in frames],
                             list(PROGRAM.states("10"*k, len(frames)-1)))
            for i, frame in enumerate(frames):
                self.assertEqual(frame.time, 193+1677*(i//4)+i%4)
                self.assertEqual(frame.head, int(frame.tape[0]) if frame.tape else None)
                self.assertEqual(frame.printed,
                                 PROGRAM.rules[frame.phase] if frame.head else "")
        expected = 259+1677*n if n < m or released else None
        self.assertEqual(result.alarm, expected)
        self.assertEqual(result.missing, expected)
        self.assertEqual(result.pulses, tuple(range(12, (expected or result.through)+1, 13)))

    def test_independent_fields(self):
        r = 3
        a, b = west_width(r), east_width(r)
        left, right = {}, {}
        for m in range(r+1):
            for n in range(r+1):
                start, size, row = patch(m, n, padding=r)
                self.assertEqual((start, size), (1-a, a+b))
                self.assertLess(row.bit_length(), size+1)
                u, v = row % (1 << a), row >> a
                self.assertEqual(left.setdefault(m, u), u)
                self.assertEqual(right.setdefault(n, v), v)
                self.assertEqual(v, east_field(n))
                self.assertEqual(v >> (533*n+82), PACKET)
        self.assertEqual(len(set(left.values())), r+1)
        self.assertEqual(len(set(right.values())), r+1)

    def test_direct_preimage(self):
        # Propagate the unsupplemented western field against fresh periodic
        # exterior. Exactly one flipped cell must remain in the observed cone.
        for m in (0, 1, 2):
            delta, first = invert(m)
            time = 193+1677*m
            self.assertEqual(first+delta.bit_length()-1, 7-time)
            origin = first-time-8
            end = time+40
            field = int("".join(str(COLUMNS[-i % 533] & 1)
                                for i in range(end, origin-1, -1)), 2)
            field ^= delta << (first-origin)
            for _ in range(time):
                field = (field << 1) ^ (field | (field >> 1))
            expected = int("".join(str(COLUMNS[-i % 533] >> 11 & 1)
                                   for i in range(32, first-1, -1)), 2)
            observed = (field >> (first-origin)) % (1 << (33-first))
            self.assertEqual(observed ^ expected, 1 << (7-first))

    def test_empty_and_tie(self):
        for m, n in ((0, 0), (1, 0), (0, 1), (1, 1), (2, 2)):
            self.check(m, n, replay(m, n, limit=4096))

    def test_generated_race(self):
        for m, n in ((4, 3), (3, 4), (4, 4)):
            result = replay(m, n, limit=8500)
            self.check(m, n, result)
            for k, samples in ((m, result.west), (n, result.east)):
                if not k % 2:
                    past = "".join(f.printed for f in samples[:2*k])
                    self.assertEqual(past, "10"*(k//2))
                    self.assertEqual(past, samples[2*k].tape)

    def test_release(self):
        for m, n in ((0, 0), (0, 3), (2, 2), (2, 3)):
            original = replay(m, n)
            altered = replay(m, n, release=True)
            self.assertEqual(altered.edit, 193+1677*m)
            self.assertEqual(original.west, altered.west)
            self.assertEqual(original.east, altered.east)
            self.check(m, n, original)
            self.check(m, n, altered, released=True)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(-1, 1)
        with self.assertRaises(ValueError):
            replay(1, -1, limit=100)
        with self.assertRaises(ValueError):
            replay(2, 1, limit=-1)
        with self.assertRaises(ValueError):
            patch(2, 3, padding=1)


if __name__ == "__main__":
    unittest.main()
