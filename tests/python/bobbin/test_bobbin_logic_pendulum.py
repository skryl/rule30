import unittest

from research.bobbin.logic_pendulum.bobbin_logic_pendulum import (
    END, ROW, TAG, UNIT, batches, run, tape,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import (
    SOURCE, State, scan, send,
)


class PendulumTests(unittest.TestCase):
    def test_tape(self):
        self.assertEqual(len(UNIT), 25)
        self.assertEqual(len(END), 23)
        for n in range(16):
            self.assertEqual(len(tape(n)), 25*n+23)
            self.assertEqual(scan(0, tape(n)), State(3, ROW*(n+1)))

    def test_all_translated_markers(self):
        for q in range(5):
            write, digits = send(q, TAG)
            suffix = ''.join(SOURCE.rules[r] for r in digits)
            self.assertGreaterEqual(len(suffix), 11)
            self.assertEqual(suffix[-11] == '1', q == 2)
            self.assertEqual(write == 3, q == 2)

    def test_exact_bank(self):
        data = tuple(batches(6))
        for n in (0, 1, 4, 9, 24, 49, 124, 249, 624, 1249):
            for block, x in zip(data, run(n, 6)):
                m, r = divmod(n+1, block.modulus)
                if r:
                    break
                self.assertEqual(x.sweep, block.sweep)
                state = scan(x.commands, x.bits)
                self.assertEqual(state, State(3, block.block*m))
                self.assertGreaterEqual(state.ones.count(3), m if block.offset else 5*m)
                self.assertEqual(block.block[-4:], TAG)
                if block.offset:
                    q, d = divmod(m, 5)
                    rem = send(3, block.block*d)
                    self.assertEqual(send(*state),
                                     State(rem.write, block.advance().block*q+rem.ones))

    def test_first_low_and_branch(self):
        schedule = ((0, 1), (1, 1), (4, 3), (5, 4), (7, 1), (9, 2), (10, 4), (12, 4))
        decisions = [x for x in batches(12) if x.offset]
        self.assertEqual([(x.sweep, x.offset) for x in decisions], list(schedule))
        for k, block in enumerate(decisions):
            self.assertEqual(block.level, k)
            rules = set()
            for m in range(1, 6):
                n = 5**k*m-1
                self.assertEqual(block.choice(n),
                                 (3+block.sweep % 3+block.offset*m) % 5)
                rules.add(block.choice(n))
                if k > 5 and not (k == 6 and m == 1):
                    continue
                for x in run(n, block.sweep+2):
                    self.assertEqual(x.front == '1', x.sweep % 3 == 1)
                    self.assertEqual(x.rear, '1' if x.sweep < block.sweep+2 or m == 5 else '0')
                self.assertEqual(x.bits.find('1'), block.sweep % 3)
                self.assertEqual(x.first_rule, block.choice(n))
            self.assertEqual(rules, set(range(5)))

    def test_commands_independently(self):
        for n, sweep, time in ((0, 2, 44), (1, 2, 90), (4, 3, 354), (9, 3, 710),
                               (24, 6, 3671)):
            observations = list(run(n, sweep))
            self.assertEqual(observations[-1].commands, time)
            steps = [bits for _, bits in SOURCE.states(tape(n), time+3)]
            for x in observations:
                self.assertEqual(steps[x.commands], x.bits)
            a = observations[-1]
            j = a.bits.index('1')
            self.assertEqual(steps[time+j], a.bits[j:])
            self.assertEqual(steps[time+j+1], a.bits[j+1:]+SOURCE.rules[a.first_rule])

    def test_rejections(self):
        with self.assertRaises(ValueError):
            tape(-1)
        with self.assertRaises(ValueError):
            next(batches(-1))
        with self.assertRaises(ValueError):
            next(run(0, -1))
        decision = list(batches(1))[1]
        with self.assertRaises(ValueError):
            decision.choice(0)


if __name__ == '__main__':
    unittest.main()
