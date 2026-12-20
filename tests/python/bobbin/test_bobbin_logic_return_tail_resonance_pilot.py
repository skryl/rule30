from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_fold import drive
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_pilot import (
    Compiler, compare, install, packets, panel, run,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

RULES = ({'a': '02', 'b': '1'}, {'a': '4', 'b': '30'})


class PilotTest(TestCase):
    def test_packets(self):
        for i, row in enumerate(packets()):
            for d, w in row.items():
                for b, path in enumerate(('411233', '424133411233')):
                    self.assertEqual(drive(path, w), (path, d if i == b else ''))

    def test_common_payload(self):
        lo, hi = compare(RULES, (2, 1), 'abba')
        self.assertEqual(lo, (1313150, 9, 2172683, State(2, (0, 2, 1, 1, 0, 2))))
        self.assertEqual(hi, (1313350, 15, 2347473, State(1, (4, 3, 0, 3, 0, 4))))

    def test_regenerated(self):
        c = Compiler()
        code = panel(c, RULES, (2, 1), 'abba')
        first = run(*install(c, code, 8), 7)
        self.assertEqual(first.state.write, 4)
        self.assertEqual(first.state.ones[-5:], (3, 0, 1, 3, 0))
        self.assertGreater(len(first.state.ones), 5)

    def test_erase(self):
        for w in ('', 'aba', 'a'*100):
            lo, hi = compare(({'a': '', 'b': ''}, {'a': '1', 'b': '2'}), (4, 0), w)
            self.assertEqual(hi.bits-lo.bits, 200)
            self.assertEqual(lo.state, State(4, ()))
            self.assertEqual(hi.state, State(0, tuple(1 if x == 'a' else 2 for x in w)))
