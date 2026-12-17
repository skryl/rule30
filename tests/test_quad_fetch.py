"""Raw controls, conditional writes and the fixed column receiver."""

from itertools import product
import unittest

from research.general.orbits import orbits
from research.quad.fetch import quad_fetch as f
from research.quad.tally import quad_tally as tally
from research.quad.threshold import quad_threshold as threshold
from research.general.rule30.rule30 import Row


class FetchTests(unittest.TestCase):
    def test_balance(self):
        for bits in product((0, 1), repeat=4):
            r = f.Record(*bits)
            self.assertEqual(len(r.page()), 46)
            self.assertEqual(threshold.total(r.page()), 0)
            self.assertEqual(r.control(), int(not (r.a or r.b)))
            self.assertEqual(r.value(), r.c & (r.d ^ (r.a | r.b)))

    def test_placement(self):
        ops = ('t00', 'dec', 'inc')
        memory = tuple(map(f.Record.parse, ('0100', '1101', '0011', '1000')))
        word = f.code(ops, memory)
        self.assertEqual(len(word), 1241*len(ops)+646)
        self.assertEqual(threshold.total(word), -594)
        for i, item in enumerate(memory):
            j = len(word)-46*i-23
            self.assertEqual(word[j:j+5], item.task())
            self.assertEqual(word[j-6:j], (threshold.PAUSE,)*6)
            self.assertEqual(threshold.total(word[:j]), -594)

    def test_detector(self):
        t = 101
        signal = '0'*t + threshold.PATTERN + threshold.PATTERN
        data = ['0']*(t+f.LAG+20)
        data[t+f.LAG+13] = '1'
        self.assertEqual(f.observe(signal, ''.join(data)), (t, 0))
        data[t+f.LAG] = '1'
        self.assertEqual(f.observe(signal, ''.join(data)), (t, 1))
        self.assertEqual(f.observe('1'*100, ''.join(data)), (None, None))

    def check_card(self, r, edit=False, backend='auto'):
        # The local crossing theorem needs six ordinary idle operations.
        ops = (threshold.PAUSE,)*6 + r.task() + (threshold.PAUSE,)*18
        source = 1184*6-78
        t = 3864*6
        lane = tally.initial(ops)
        row = Row(lane.data, lane.start+source, lane.left, lane.right)
        events = sorted(f.display(r, t, 0, edit))
        action = (t+1035, -423) if edit else None
        _, data = orbits.sample(row, [(u, i, 1) for u, i, _ in events], backend, flip=action)
        self.assertEqual(data, [str(b) for _, _, b in events])

    @unittest.skipUnless(orbits.EXE.is_file(), 'native runner required for the batch')
    def test_all_cards(self):
        for values in product((0, 1), repeat=4):
            r = f.Record(*values)
            with self.subTest(values=values):
                self.check_card(r)
                if values[:2] == (0, 1):
                    self.check_card(r, True)

    def test_reference(self):
        self.check_card(f.Record.parse('0011'), backend='python')

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            f.Record.parse('1003')
        with self.assertRaises(ValueError):
            f.code(('inc',), (f.Record.parse('0011'),))
        with self.assertRaises(ValueError):
            list(f.display(f.Record.parse('0011'), 0, 0, True))


if __name__ == '__main__':
    unittest.main()
