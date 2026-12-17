import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.balance.forward_loom_balance import score
from research.forward_loom.offset.forward_loom_offset import raw
from research.forward_loom.strike.forward_loom_strike import schedule, script
from research.general.sparse_tag.sparse_tag import PROGRAM, source


class StrikeTest(unittest.TestCase):
    def test_sensitivity(self):
        for d, m, n, b in product(range(3), range(6), range(6), range(2)):
            w = raw(d, m, n, b)
            i, tape, age = schedule(len(w))
            z = launch(0, w) + age
            work, k = script(w)
            self.assertEqual(script(raw(d, m, n, 1-b)), (work, k))
            hit = m+b != n+1
            chosen = m in (n, n+1)
            self.assertEqual(z == launch(3*i, tape), chosen and hit)
            self.assertEqual(source(w).mark is not None, hit)
            if chosen and hit:
                self.assertEqual(source(w).mark, i)
                actual = next(s for j, s in enumerate(PROGRAM.states(w, i)) if j == i)
                self.assertEqual(actual, (3, tape))
            else:
                # A parse address must be the least set bit. Its low six
                # digits cannot be the start of any nonempty tape.
                self.assertIn((z // (z & -z)) % 64, (1, 63))
            for pin in (0, 1):
                self.assertEqual(score(work, pin) != k, bool(pin) if chosen else True)
                if chosen:
                    self.assertEqual(score(work, pin), k+4*pin)

    def test_invalid(self):
        for x in (0, 2, 28, 56, 112, 224):
            with self.assertRaises(ValueError):
                schedule(x)
