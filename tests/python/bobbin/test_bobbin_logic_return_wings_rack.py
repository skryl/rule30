"""Generated register arrays and their one-orbit cyclic-tag update."""
from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_wings_rack as rack
from research.bobbin.logic_return.bobbin_logic_return_fold import drive
from research.bobbin.logic_return.bobbin_logic_return_wings import left, right


class TestWingsRack(TestCase):
    def test_ports(self):
        for b in range(2):
            self.assertEqual(drive(rack.HEAD[b], rack.ALIGN), (rack.PULSE[b], ''))
            self.assertEqual(drive(rack.PULSE[b], rack.TURN), (rack.LANE[b], ''))
            self.assertEqual(drive(rack.PULSE[b], rack.STOP), (rack.POINT[b], ''))
            for i, d in product(range(2), range(5)):
                self.assertEqual(drive(rack.PULSE[b], rack.PACKETS[i][d]),
                                 (rack.PULSE[b], str(d) if i == b else ''))

    def test_endpoints(self):
        for b, n in product(range(2), (0, 1, 7, 50)):
            s = rack.HOME+'0'+rack.POINT[b][:3]+rack.DRAIN[b]
            t = rack.END+rack.POINT[b]+rack.DRAIN[b][1:]+'0'
            self.assertEqual('1'+t, s+'0')
            self.assertEqual(drive(s, left((5 if b else 2)+5*n)),
                             (rack.MIDDLE+rack.HEAD[b]+rack.REST[b], ''))
            self.assertEqual(drive(rack.MIDDLE+rack.LANE[b]+rack.WASH[b], right(n)),
                             (rack.HOME+rack.PULSE[b]+rack.AFTER[b], '2'*(n+5+3*b)))

    def test_same_code(self):
        compiler = rack.Rack()
        controls = compiler.compile(('01',), 1, 3)
        for initial, expected in (('101', (12, 15, 2, 5)), ('001', (7, 10))):
            raw, node = compiler.install(controls, rack.fresh(initial))
            _, t, _, raw, node = rack.execute(raw, node, 32)
            fields = tuple((right(n) if i else left(n), 1) for i, n in enumerate(expected))
            self.assertTrue(rack.matches(raw, node, t, fields, cursor=1))

    def test_generated_head(self):
        # At step two the head is the first digit written by step one.
        result = rack.replay(('10', '11', '1'), rack.fresh('1'), 3)
        self.assertEqual(result[:5], ('11', (10, 10), 96, 75396812882168786,
                                      537296374291630790))
        self.assertEqual(rack.replay(('0', '111'), (5,), 2).queue, '')

    def test_unbounded_fields(self):
        n = 5**20
        result = rack.replay(('11', ''), (n+2, n+5, n+2), 2)
        self.assertEqual((result.queue, result.counts), ('0', (n+17,)))

    def test_limits(self):
        self.assertEqual(rack.replay(('',), (), 1).queue, '')
        self.assertEqual(rack.replay(('',), (0, 2), 0).queue, '10')
        with self.assertRaises(ValueError):
            rack.replay(('',), (3,), 1)
        with self.assertRaises(ValueError):
            rack.replay((), (), 1)
