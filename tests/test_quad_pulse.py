"""One raw pulse and the immediately following bit, all at site -1757."""

from itertools import product
import unittest

from research.general.orbits import orbits
from research.quad.pulse import quad_pulse as pulse
from research.quad.tally import quad_tally as tally
from research.general.rule30.rule30 import Row


class PulseTests(unittest.TestCase):
    def test_prefix_table(self):
        word = pulse.PULSE
        for n in range(len(word)):
            for b in (0, 1):
                text = word[:n]+str(b)
                want = max(j for j in range(13) if text.endswith(word[:j]))
                self.assertEqual(pulse.NEXT[b][n], want)

    def test_stops_at_first_bit(self):
        def one():
            yield from '1000111110'+pulse.PULSE+'0'
            self.fail('receiver read past the first answer')

        self.assertEqual(pulse.receive(one()), 0)
        self.assertEqual(pulse.receive(pulse.PULSE+'1'+pulse.PULSE+'0'), 1)
        self.assertIsNone(pulse.receive('0'*30+pulse.PULSE))
        self.assertIsNone(pulse.receive('01'*600))
        self.assertEqual(pulse.first(pulse.PULSE), (0, None))

    def check(self, pair, backend, edit=False):
        r = pulse.record(pair)
        ops = ('t10',)*6+r.task()+('t10',)*2
        marker = 1184*6-78
        t = 3864*6
        q = r.control() ^ int(edit)
        start = t+(5685 if q else 5504)
        lane = tally.initial(ops)
        x = Row(lane.data, lane.start+marker, lane.left, lane.right)
        windows = [(s, pulse.SITE, 1) for s in range(start+80)]
        action = (t+1035, -423) if edit else None
        _, data = orbits.sample(x, windows, backend, flip=action)
        self.assertEqual(pulse.first(''.join(data)), (start, q))
        self.assertEqual(pulse.receive(data), q)

    @unittest.skipUnless(orbits.EXE.is_file(), 'native runner required')
    def test_each_pair(self):
        for a, b in product('01', repeat=2):
            self.check(a+b, 'auto')
        self.check('01', 'auto', True)

    def test_reference(self):
        self.check('00', 'python')
        self.check('01', 'python', True)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            pulse.record('10x')
        with self.assertRaises(ValueError):
            pulse.replay(('inc',), ('00', '01'), flip=True)
        with self.assertRaises(ValueError):
            pulse.replay(('t00',), ('00', '01'), flip=True)


if __name__ == '__main__':
    unittest.main()
