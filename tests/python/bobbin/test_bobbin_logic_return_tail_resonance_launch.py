import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_launch import (
    CURSOR, delay, digits, install, launch, replay, twice,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE


class LaunchTest(unittest.TestCase):
    def test_switch(self):
        for arms in (('213', '0011'), ('', '32104'), ('', '')):
            for n in (None, 0, 17):
                seen = []
                for b in range(2):
                    raw, node, pin = install(arms, b, n)
                    seen.append(raw.bits(node))
                    out = launch(arms, b, n)
                    self.assertEqual(out.sweeps, delay(b))
                    expected = State(0 if n is None else CURSOR[b], digits(arms[b])+(2,)*(n or 0))
                    self.assertEqual(out.state, expected)
                self.assertEqual(seen[0][pin], '0')
                self.assertEqual(seen[1], seen[0][:pin]+'1'+seen[0][pin+1:])

    def test_replay(self):
        for pair in (('', '1100110011'), ('1010101', '01110')):
            for b in range(2):
                t, tape = replay(pair, b)
                self.assertEqual(t % 5, len(pair[b]) % 5)
                self.assertEqual(tape, ''.join(TABLE[i % 5] for i, c in enumerate(pair[b]) if c == '1'))

    def test_handoff(self):
        choices = (('0', '2'), ('4', '1'))
        increments = (2, 5)
        selectors = (1, 0)
        for b, cost in enumerate((96572275, 176701645)):
            elapsed, state = twice(choices, selectors, increments, b, 3)
            self.assertEqual(elapsed, cost)
            i = selectors[b]
            self.assertEqual(state, State(CURSOR[i], digits(choices[b][i])+(2,)*(3+increments[b])))

    def test_input(self):
        for args in ((('0', '1'), 2), (('4', '5'), 1), (('1', '2'), 1, -1)):
            with self.assertRaises(ValueError):
                launch(*args)


if __name__ == '__main__':
    unittest.main()
