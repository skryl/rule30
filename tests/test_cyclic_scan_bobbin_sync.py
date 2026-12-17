import itertools
import unittest

from research.cyclic.scan_bobbin_sync import cyclic_scan_bobbin_sync as s
from research.cyclic.scan_bobbin_circuit import cyclic_scan_bobbin_circuit as c
from research.cyclic.scan_bobbin_clock.cyclic_scan_bobbin_clock import literal


class SyncTests(unittest.TestCase):
    def test_four_sweeps(self):
        for op, width in ((c.both, 572), (c.neither, 667)):
            g = op('a', 'b')
            m = s.build(1, g)
            self.assertEqual(len(m.pins), width)
            for a, b in itertools.product((False, True), repeat=2):
                assignment = {'a': a, 'b': b}
                word = c.draw(m.pins, assignment)
                rows = list(c.generations(word, 4))
                self.assertTrue(all(row.state.write == 0 for row in rows))
                self.assertEqual(sum(len(row.tape) for row in rows[1:]), s.PRICE[g[0]])
                self.assertEqual(rows[4].state.ones, (3,) if c.value(g, assignment) else ())

    def test_nested_fixed_charge(self):
        g = c.neither(c.both('a', 'b'), c.neither('a', 'b'))
        m = s.build(2, g)
        for a, b in itertools.product((False, True), repeat=2):
            rows = list(c.generations(c.draw(m.pins, {'a': a, 'b': b}), 8))
            self.assertEqual(rows[-1].time+len(rows[-1].tape), m.date)
            self.assertEqual(rows[-1].state.ones, (3,) if a != b else ())

    def test_common_launch(self):
        gs = [c.both('a', 'b'), c.neither('a', 'b')]
        m = s.panel(gs)
        self.assertEqual(5*len(m.pins), 1334960)
        self.assertEqual(m.date, 1966350)
        for a, b in itertools.product((False, True), repeat=2):
            now = s.replay(m, gs, {'a': a, 'b': b})
            self.assertEqual(now.time, 1966350)
            self.assertEqual(now.tape, literal(('01', '00', '00', '10')[2*a+b]))


if __name__ == '__main__':
    unittest.main()
