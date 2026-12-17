import unittest
from itertools import product

from research.double_tape_pent.overview.double_tape_pent import install, tape
from research.double_tape_pent.radix_clock.double_tape_pent_radix_clock import PERIOD, PHASE, WRITE, instruction, program, replay


def states(rules, word, n):
    """Reference transition on the three live and two empty labels."""
    q = PHASE[word]
    yield q
    for i in range(n):
        last = i % len(rules) == len(rules)-1
        if q in (0, 1):
            q = 3 if last else 0
        elif q == 3:
            q = 0 if last else 3
        elif q == 2:
            q = 4
        else:
            q = PHASE[rules[i % len(rules)]]
        yield q


class RadixClockTest(unittest.TestCase):
    def test_program(self):
        for mark, rule in product((False, True), PHASE):
            self.assertEqual(instruction(mark, rule).period, PERIOD)
        loops = program(("01", ""), 5)
        self.assertEqual(loops[2:], loops[:-2])
        lower = tape(loops)
        x, y = install(lower, PHASE[""]), install(lower, PHASE["1"])
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data))
                          if a != b], [-2])

    def check_orbit(self, rules, word, n):
        run = replay(rules, word, n)
        s = list(states(rules, word, n))
        m = len(rules)
        self.assertEqual(len(run.column), n*PERIOD)
        self.assertEqual(run.written, tuple(("00", "00", "01", "11", "10")[q] for q in s[:-1]))
        self.assertEqual(run.serial, run.written)
        self.assertEqual(run.pulses, tuple(i*PERIOD+6034 for i in range(n) if s[i+1] == 0))
        self.assertEqual(run.gaps, tuple(i*PERIOD+1253 for i in range(m, n)
                                        if (s[i+1] == 0) != (s[i+1-m] == 0)))

    def test_live_and_halted(self):
        for word in PHASE:
            self.check_orbit(("01", ""), word, 5)

    def test_other_cycles(self):
        for rule in PHASE:
            self.check_orbit((rule,), "1", 3)
            self.check_orbit((rule, "01", "1"), "1", 5)

    def test_edits(self):
        n = 7
        baseline = replay(("01", ""), "1", n)
        self.assertEqual((baseline.gaps, baseline.pulses), ((), ()))
        for i in range(4):
            run = replay(("01", ""), "1", n, edit=(i, i % 2))
            self.assertEqual(run.written[:i+1], baseline.written[:i+1])
            self.assertEqual(run.serial[i], "00")
            self.assertEqual(run.column[:i*PERIOD+WRITE+1], baseline.column[:i*PERIOD+WRITE+1])
            self.assertEqual(run.gaps, tuple(j*PERIOD+1253 for j in range(2, n)
                                            if j >= i+2 or (i == j and i % 2 == 0)))
            self.assertEqual(run.pulses, tuple(j*PERIOD+6034 for j in range(i, n)
                                              if i//2 % 2 == (j+1)//2 % 2))

    def test_input_checks(self):
        for rules, word in (((), "1"), (("00",), ""), (("",), "10")):
            with self.assertRaises(ValueError):
                replay(rules, word, 0)
        self.assertEqual(replay(("01",), "", 0).column, "")
        with self.assertRaises(ValueError):
            replay(("01",), "", 0, edit=(0, 1))


if __name__ == "__main__":
    unittest.main()
