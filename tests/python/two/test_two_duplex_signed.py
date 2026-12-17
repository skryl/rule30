from itertools import product
from unittest import TestCase

from research.double_tape.alarm.double_tape_alarm import finish, src
from research.general.orbits.orbits import cone, sample
from research.two.duplex_signed.two_duplex_signed import Trace, install, words


class SignedTransfer(TestCase):
    def test_all_routes(self):
        for p in product((0, 1), repeat=2):
            for x, y in product((0, 4), (0, 1, 2, 7)):
                a = install(x, y, p)
                for flip in (False, True):
                    z = (x == 0) ^ flip
                    credit = p[z]
                    q = (y % 2 == credit)
                    failed = (not credit and y == 0)
                    result = y+1 if credit else max(0, y-1)
                    seen = a.replay(flip=flip, extra=202)
                    self.assertEqual(seen[:7], ((x, y), (max(0, x-1), result), x == 0,
                                                z, credit, q, failed))
                    self.assertEqual(seen.hits[:1], (a.deadline,) if failed else ())

    def test_intervention(self):
        a = install(64, 0)
        self.assertEqual(a.handoff, (32, 976))
        self.assertEqual(a.replay(), Trace((64, 0), (63, 0), 0, 0, 0, 1, 1, (800,)))
        self.assertEqual(a.replay(flip=True, extra=2500),
                         Trace((64, 0), (63, 1), 0, 1, 1, 0, 0, ()))
        b = install(64, 63)
        self.assertEqual(b.replay().outputs, (63, 62))
        self.assertEqual(b.replay(flip=True).outputs, (63, 64))

    def test_unchanged_receiver(self):
        a, b = install(0, 0), install(0, 0, enable=0)
        self.assertEqual((a.row.start, a.row.left), (b.row.start, b.row.left))
        self.assertEqual([a.row.start+i for i, (u, v) in enumerate(
            zip(a.row.data, b.row.data, strict=True)) if u != v], [a.origin])
        self.assertFalse(a.replay().hits)
        self.assertEqual(b.replay().hits, (b.deadline,))
        self.assertEqual(a.replay(flip=True).hits, b.replay().hits)
        self.assertEqual(cone(a.row, src(a.n), a.origin), cone(b.row, src(b.n), b.origin))

    def test_long_carry_and_borrow(self):
        x = 4**10
        for y in (2*4**12-1, 2*4**12):
            a = install(x, y)
            self.assertEqual(a.replay().outputs, (x-1, y-1))
            self.assertEqual(a.replay(flip=True).outputs, (x-1, y+1))
            self.assertLessEqual(finish(a.n), 112*a.n+816)

    def test_all_openings(self):
        a = install(33, 34)
        u = [(8*i, a.origin-8*i-16, 16) for i in range(a.n)]
        expected = [f"{w:016b}"[::-1] for w in words(33, 34, a.k, a.l, (0, 1))]
        for edit in (None, a.handoff):
            self.assertEqual(sample(a.row, u, "python", flip=edit)[1], expected)

    def test_invalid(self):
        for pair in ((-1, 0), (1, -1)):
            with self.assertRaises(ValueError):
                install(*pair)
        with self.assertRaises(ValueError):
            install(0, 0, (1, 2))
