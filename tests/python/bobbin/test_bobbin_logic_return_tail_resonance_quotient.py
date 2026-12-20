import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_quotient import (
    DURATION, DROP, HISTORY, UNIT, Quotient, State, conjunction, digits, read, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class QuotientTest(unittest.TestCase):
    def test_controller_and_quotient(self):
        for n, cost in ((5, 81204223), (16, 147295193), (0, None), (501, None)):
            q, b = divmod(n, 5)
            out = replay(('021', '340'), n)
            self.assertEqual(out.bits, 15386829+30*n)
            self.assertEqual(out.selector, b)
            self.assertEqual(out.sweeps, 37-b)
            self.assertEqual(out.state, State((3, 0)[b], digits(('021', '340')[b])+(2,)*q))
            if cost:
                self.assertEqual(out.commands, cost)

    def test_charge(self):
        for m, route in enumerate(HISTORY, 1):
            out, word = drive(digits(route), (2,))
            self.assertEqual(out, digits(route))
            for p in range(5):
                self.assertEqual(send(p, word), send(p, digits(UNIT*m)))
        self.assertEqual(drive(digits(DROP), (2,)), (digits(DROP), ()))

    def test_reenter_and_erase(self):
        c = Quotient()
        terminal = State(3, (0, 1))
        site = c.site(0, (c.link(2, 3, 2, c.text('220'), 0), c.finish(1, terminal)))
        for b in range(2):
            raw, node = c.entry(0, site, 5*3+b)
            elapsed = 0
            for _ in range(DURATION[b]+len(DROP if b else HISTORY[1])+1):
                size = raw.length[node]
                raw, node = raw.sweep(node, elapsed % 5)
                elapsed += size
            self.assertEqual(elapsed, (2449746715, 4531772960)[b])
            target = send(2, digits('220'+UNIT*(2*3+3)))
            self.assertEqual(read(raw, node, elapsed), terminal if b else target)

    def test_synchronized_program(self):
        for n, commands in ((25, 709478676991250), (26, 1317166882998300),
                            (30, 709478677002120), (31, 1317172439594895)):
            bits, t, out = conjunction(n)
            self.assertEqual(bits, 133754488403620+30*n)
            self.assertEqual(t, commands)
            self.assertEqual(out, State(0, () if n == 31 else (0,)))

    def test_unsupported(self):
        with self.assertRaises(ValueError):
            replay(('', ''), 2)
        with self.assertRaises(ValueError):
            replay(('', ''), -1)


if __name__ == '__main__':
    unittest.main()
