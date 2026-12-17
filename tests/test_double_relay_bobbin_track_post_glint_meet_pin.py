"""Exhaustive base case, growing gaps and independent light cones."""
import itertools
import random
import unittest

from research.double_relay_bobbin_track.post_glint_meet_pin.double_relay_bobbin_track_post_glint_meet_pin import geometry, install, run
from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay
from research.flare.track_coincide_early.flare_track_coincide_early import PAYLOAD, fields


def word(q, a, b, filler=0):
    w = [str(filler)] * (9 * q)
    w[::2*q] = ["0", str(a), "0", str(b), "0"]
    return "".join(w)


class Match(unittest.TestCase):
    def check(self, w):
        a, b = fields(w)
        q = len(w) // 9
        d = 418 * q - 49
        through = d + 141
        actual = replay(PAYLOAD, w, through)
        self.assertEqual(actual.empty, None if a or b else 360 * q)
        x = install(w)
        for flip in (False, True):
            h = run(x, q, through, flip)
            self.assertEqual(h.flights, ((a, 1 - b),) * (2*q))
            self.assertEqual(h.equality, a == b)
            self.assertEqual(h.output, int(not (a or b)))
            if (actual.empty is not None) != flip:
                self.assertEqual(h.double_zero, d)
                self.assertTrue(any(j >= d + 100 for j in h.echoes))
            else:
                self.assertIsNone(h.double_zero)
                self.assertEqual(h.echoes, ())

    def test_exhaustive_small(self):
        for bits in itertools.product("01", repeat=6):
            self.check("0" + "".join(bits[:3]) + "0" + "".join(bits[3:]) + "0")

    def test_growing_flights_and_arbitrary_filler(self):
        rng = random.Random(83)
        for q in (2, 4, 8, 16):
            for a, b in itertools.product((0, 1), repeat=2):
                w = list(rng.choices("01", k=9*q))
                w[::2*q] = ["0", str(a), "0", str(b), "0"]
                w = "".join(w)
                self.check(w)
                self.assertEqual(install(w), install(word(q, a, b)))
                template = install(word(q, 0, 1))
                row = install(w)
                self.assertEqual((row.start, row.left, row.right),
                                 (template.start, template.left, "0"))
                self.assertEqual([row.start+i for i, (x, y) in
                                  enumerate(zip(row.data, template.data)) if x != y],
                                 ([206*q-24] if a else []) + ([210*q-24] if not b else []))

    def test_live_edit_at_every_even_tick(self):
        for q in (1, 2, 4, 8):
            for a, b in itertools.product((0, 1), repeat=2):
                x = install(word(q, a, b))
                y = install(word(q, 1 - a, b))
                through = 418*q + 130
                expected = run(y, q, through)
                for u in range(0, 2*q, 2):
                    changed = run(x, q, through, edit_at=u)
                    self.assertEqual(changed.flights[:u], ((a, 1 - b),) * u)
                    self.assertEqual(changed.flights[u:], expected.flights[u:])
                    self.assertEqual(changed.equality, expected.equality)
                    self.assertEqual(changed.output, expected.output)
                    self.assertEqual(changed.double_zero, expected.double_zero)
                    self.assertEqual(changed.echoes, expected.echoes)

    def test_direct_cones(self):
        for a, b in itertools.product((0, 1), repeat=2):
            x = install(word(1, a, b))
            h = run(x, 1, 500)
            history = list(x.cone(1, 2, 500))
            self.assertEqual(h.double_zero, next((i for i in range(1, 501)
                if not (history[i][1] or history[i - 1][1])), None))
            self.assertEqual(h.echoes, tuple(i for i in range(11, 501)
                             if history[i] != history[i-11]))
            q = 8
            t, p = geometry(q)
            x = install(word(q, a, b))
            y = install(word(q, 1 - a, b))
            lo, hi = p - 2*t, p + 2*t
            for i, (u, v) in enumerate(zip(x.cone(lo, hi, t), y.cone(lo, hi, t))):
                if i < 2*q and i % 2 == 0:
                    self.assertEqual([lo+j for j in range(len(u)) if u[j] != v[j]],
                                     [p-t+2+i])
                if i == 2*q:
                    self.assertEqual(u[p-lo], a == b)
                if i == t:
                    self.assertEqual(u[p-lo], not (a or b))

    def test_invalid(self):
        for w in ("", "0"*27, "1"*9, "0000000x0", "0"*8):
            with self.assertRaises(ValueError):
                install(w)
        x = install(word(2, 0, 0))
        for u in (-2, 1, 4):
            with self.assertRaises(ValueError):
                run(x, 2, 900, edit_at=u)
        with self.assertRaises(ValueError):
            run(x, 2, 900, True, edit_at=0)
        with self.assertRaises(ValueError):
            run(x, 2, 10)


if __name__ == "__main__":
    unittest.main()
