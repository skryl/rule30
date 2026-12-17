from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.penta.difference.penta_difference import (BASE, BURST, DATES, DISPLAY, LEFT_MASK, RAW, RIGHT_MASK,
                              SPACER, arrival, beat, control, edit, follow, generated,
                              install, packet, pin, replay, source, verify)
from research.general.rule30.rule30 import words


class DifferenceSource(TestCase):
    def test_controls_and_masks(self):
        self.assertFalse(LEFT_MASK & RIGHT_MASK)
        self.assertEqual(len(set(RAW)), 24)
        self.assertEqual(len(set(DISPLAY)), 18)
        self.assertEqual(DATES, tuple(sorted(set(DATES))))
        for x, y in product((0, 1), repeat=2):
            c = control(x, y)
            self.assertEqual((len(c), c[7], c[23]), (24, str(x), str(y)))
            self.assertEqual(int(packet(x, y)[9]), x ^ y)
            r = install(source(str(x), str(y)))
            self.assertEqual((r.start, len(r.data), r.right), (90, 984, SPACER*2))
            self.assertEqual(int(r.data[492:][::-1], 2),
                             BASE ^ LEFT_MASK*x ^ RIGHT_MASK*y)
            verify(r, str(x), str(y), ())

    def test_short_tapes(self):
        for u in words(4):
            for w in product("01", repeat=len(u)):
                v = "".join(w)
                self.assertEqual(len(generated(u, v)), len(u))
                self.assertEqual(follow(source(u, v))[1], u != v)

    def test_simultaneous_changes(self):
        u, v, indices = "011010", "100110", (0, 1, 4)
        a, b = (install(source(w, v)) for w in (u, edit(u, indices)))
        _, rows = sample(a, [(1, 0, 6100)])
        _, edited = sample(b, [(1, 0, 6100)])
        self.assertEqual([j for j, (x, y) in enumerate(zip(rows[0], edited[0])) if x != y],
                         [pin(i) for i in indices])
        verify(a, u, v, indices)

    def test_heartbeat(self):
        normal = "".join(beat(t) for t in range(442))
        self.assertNotIn(BURST, normal*2)
        self.assertEqual(normal[332:341], "111111101")
        self.assertTrue(all(arrival(i) % 442 == 340 for i in range(45)))

    def test_bad_input(self):
        for a, b in (("10", "001"), ("a", "0")):
            with self.assertRaises(ValueError):
                source(a, b)
        for i in (-1, 2):
            with self.assertRaises(ValueError):
                edit("01", [i])


@skipUnless(EXE.is_file(), "build orbit_fast")
class DifferencePhysical(TestCase):
    def test_first_difference(self):
        for n in range(3):
            for ab in product("01", repeat=2*n):
                u, v = "".join(ab[:n]), "".join(ab[n:])
                result = replay(u, v)
                self.assertEqual(result.halts, u != v)
                self.assertEqual(result.first_hit, result.first_burst_end)

    def test_reveal_next(self):
        for flips, alarm, done, commands in (
                ((), 18462, True, 432),
                ((2,), 38352, True, 428),
                ((2, 5), None, False, 427)):
            result = replay("011001", "010000", flips)
            self.assertEqual(result.first_hit, alarm)
            self.assertEqual(result.first_burst_end, alarm)
            self.assertEqual(result.first_broken_beat, alarm)
            self.assertEqual(result.halts, done)
            self.assertEqual(result.commands, commands)
            self.assertEqual(result.through, 44982)


if __name__ == "__main__":
    main()
