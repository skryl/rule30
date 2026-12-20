from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_boundary_pulse_alarm as alarm
from research.bobbin.logic_return import bobbin_logic_return_tail_boundary_pulse_home as home
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.restart.hidden_tile_restart import PIN


class HomeTest(TestCase):
    def test_common_stock(self):
        west = '10010111101000100000'*21
        for p in (False, True):
            x, y = (home.prepare(a, west, p) for a in (0, 1))
            self.assertEqual(x.start, y.start)
            self.assertEqual([x.start+i for i, (u, v) in enumerate(zip(x.data, y.data))
                              if u != v], [56])
            for a, board in enumerate((x, y)):
                windows = [(92, -len(west), len(west)), (92, 0, 10)]
                _, (payload, code) = sample(board, windows)
                self.assertEqual(payload, west)
                self.assertEqual(int(code[::-1], 2), 643 if a == p else 515)


@skipUnless(PIN.is_file() and EXE.is_file(), 'build hidden_tile_pin and the orbit runner')
class AlarmTest(TestCase):
    def test_recycling(self):
        self.assertEqual(home.replay(0)[1], 'yeehdzgy')
        self.assertEqual(home.replay(1)[1], 'zyxgzdxz')

    def test_full_scan(self):
        for a in (0, 1):
            row, layout = alarm.nand(a, '')
            self.assertEqual(row[-layout.offset-9], a)
            r = alarm.observe(row, layout, scan=True)
            self.assertEqual(r.signal, a)
            self.assertEqual(r.alarms, (14616,) if a else ())

    def test_nand_one(self):
        for a in (0, 1):
            row, layout = alarm.nand(a, '1')
            r = alarm.observe(row, layout)
            self.assertEqual(r.signal, 1-a)
            self.assertEqual(r.alarms, (layout.date,) if not a else ())

    def test_countdown_gate(self):
        op = alarm.loop.Op(0, 1, 1, 0)
        x, d = alarm.countdown(0, (op,), 0)
        y, e = alarm.countdown(1, (op,), 0)
        self.assertEqual(d, e)
        self.assertEqual(d.offset % 20, 0)
        self.assertEqual(x.start, y.start)
        self.assertEqual(x.data[:-6116], y.data[:-6116])
        fired = alarm.observe(x, d)
        quiet = alarm.observe(y, e)
        self.assertEqual((fired.signal, fired.alarms), (0, (227648,)))
        self.assertEqual((quiet.signal, quiet.alarms), (1, ()))
        # An intervention only in this separate diagnostic orbit.
        changed = alarm.observe(y, e, flip=(40, 40-36-30-e.offset))
        self.assertEqual(changed, fired)
