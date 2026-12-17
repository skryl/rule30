"""Fast arithmetic cross-checks for long runs. Native replay is separate."""
from itertools import product
from unittest import TestCase

from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import body, launch
from research.copper_guard.overview.copper_guard import FLAG, encode, target
from research.general.rule30.rule30 import Program, words


def period(age):
    """Physical gap order is equivalent to order of these powers of two."""
    return age & -age


def read(start, scout):
    # Jump between wins in the arithmetic model, independently of the tape.
    modulus = 2*period(start)
    candidate = (scout//modulus+302)*modulus
    last = candidate+512*modulus
    if period(candidate) == period(last):
        return None, start, last
    bit = period(candidate) > period(last)
    return bit, candidate if bit else last, last


def chase(base, scout, displacement):
    # All head positions are absolute stream ages in this validation model.
    anchor = base
    while True:
        bit, anchor, scout = read(anchor, scout)
        if bit is None:
            break
    k = period(anchor)
    assert scout % k == 0
    # Batch B//3 complete periods at speed three, then one at speed B%3.
    cycles, residue = divmod(displacement, 3)
    base += 3*cycles*k
    scout += cycles*k
    base += residue*k
    scout += k
    assert scout <= base
    return base


class TestGuardForward(TestCase):
    def test_monotone(self):
        for rules in product(("", "0", "10", "111"), repeat=2):
            for mark in range(2):
                p = Target(Program(rules), mark)
                q = target(p)
                for word in words(3):
                    s = r = launch(0, encode(word))
                    for i, (phase, tape) in enumerate(p.program.states(word, 24)):
                        self.assertEqual(s, launch(12*i, encode(tape)))
                        self.assertTrue(s <= r < s+2**(12*i))
                        head, base, scout = read(s, r)
                        self.assertGreater(scout, r)
                        if not tape:
                            self.assertIsNone(head)
                            break
                        self.assertEqual(head, tape[0] == "1")
                        self.assertEqual(base, launch(12*(i+1), encode(tape[1:])))
                        selected = q.program.rules[4*phase+3] if head else ""
                        if selected:
                            s = r = chase(base, scout, body(selected))
                        else:
                            s, r = base, scout
                        self.assertEqual(s, launch(12*(i+1), encode(tape[1:])+selected))
                        if selected == FLAG:
                            self.assertEqual(phase, mark)
                            self.assertIs(head, True)
                            break
