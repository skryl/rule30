"""Synchronized binary substitutions, including a full source replay."""
from functools import cache
from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_subst_step as step
from research.bobbin.logic_return.bobbin_logic_return_fold import drive
from research.bobbin.logic_return.bobbin_logic_return_subst import active


class TestSubstitutionStep(TestCase):
    def test_lane_and_letters(self):
        for b in range(2):
            lane, finish = step.LANE[b], step.FINISH[b]
            self.assertEqual(len(lane)+len(finish), 52)
            self.assertEqual(drive(active(b), step.LEAD), (lane, ""))
            self.assertEqual(drive(lane, "3"*b + step.TRIGGER),
                             (active(b)[1:] + step.CURSOR[b], ""))
            for i in range(2):
                data = step.payload(str(i))
                image = step.IMAGES[b][i]
                self.assertEqual(drive(lane, data), (lane, image))
                self.assertEqual(drive(finish, image),
                                 (finish, step.payload(step.update(b, str(i)))))

    def test_directives(self):
        for k in range(8):
            for bits in product(range(2), repeat=k):
                data = "001"
                for b in bits:
                    data = step.update(b, data)
                self.assertEqual(step.decode(data.count("0"), data.count("1")),
                                 "".join(map(str, bits)))

    def test_single_pin(self):
        arms = ("032", "43")
        a, u, i = step.install(arms, "001", 0)
        b, v, j = step.install(arms, "001", 1)
        self.assertEqual(i, j)

        @cache
        def changes(x, y):
            self.assertEqual(a.length[x], b.length[y])
            if x < 3:
                self.assertLess(y, 3)
                return () if x == y else ((0, x, y),)
            l, r = a.nodes[x]
            s, t = b.nodes[y]
            return changes(l, s) + tuple((k+a.length[l], a1, b1)
                                          for k, a1, b1 in changes(r, t))

        self.assertEqual(changes(u, v), ((i, 1, 2),))

    def test_source(self):
        arms = ("032", "43")
        for w in ("", "001", "101001101"):
            for b in range(2):
                r = step.replay(arms, w, b)
                self.assertEqual(r.sweeps, 52)
                self.assertEqual(r.state, (0, tuple(map(int, arms[b]+step.payload(step.update(b, w))))))
                if w == "001":
                    self.assertEqual(r.bits, 57_776_499)
                    self.assertEqual(r.commands, (306_966_329, 555_079_635)[b])

    def test_invalid(self):
        for pair in ((1, 0), (2, 2), (3, 1), (0, -1), (4, 1)):
            with self.assertRaises(ValueError):
                step.decode(*pair)
        for args in ((("1", "2"), "01", 2), (("1",), "", 1),
                     (("4", "5"), "", 0), (("1", "2"), "12", 1)):
            with self.assertRaises(ValueError):
                step.install(*args)
