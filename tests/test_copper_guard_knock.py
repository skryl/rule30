from unittest import TestCase, skipUnless

from research.compass_bell.overview.compass_bell import Target
from research.copper_guard.overview.copper_guard import FLAG, encode, target
from research.copper_guard.knock.copper_guard_knock import knock, replay
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row, words


class TestGuardKnock(TestCase):
    def test_return_ordinal(self):
        for rules in (("1", ""), ("110", "01"), ("0", "1", "11")):
            for mark in range(len(rules)):
                p = Target(Program(rules), mark)
                q = target(p)
                for w in words(4):
                    first = next(((i, u) for i, (k, u) in enumerate(p.program.states(w, 16))
                                  if k == mark and u.startswith("1")), None)
                    if first is None:
                        continue
                    i, u = first
                    m = i+len(u)
                    returns = q.program.states(encode(w), 4*m)
                    self.assertEqual(next(k for k, (_, v) in enumerate(returns)
                                          if k % 4 == 0 and v.startswith(FLAG)), 4*m)

    @skipUnless(EXE.is_file(), "requires orbit_fast")
    def test_both_parities(self):
        for j in (0, 1):
            _, d, rows = replay(j)
            self.assertEqual(d, 13+j)
            for word, start, site, tick, pairs in rows:
                self.assertEqual(tick, d//2-1)
                self.assertEqual(pairs[:tick], ["00"]*tick)
                self.assertEqual(knock(pairs), (tick, word == FLAG))
                if word != FLAG:
                    continue
                self.assertEqual(pairs[tick:], ["01", "11", "10"])
                windows = [(start+i, site, 2) for i in range(len(pairs))]
                for dt in (-start, -11, 0, 2, 6):
                    _, changed = sample(Row("11"), windows, flip=(start+dt, start-2-d+dt))
                    self.assertEqual(knock(changed), (tick, False))
