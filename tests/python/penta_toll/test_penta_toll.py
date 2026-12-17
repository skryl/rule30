from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_six.hidden_tile_holly_six import VERTICAL
from research.general.orbits.orbits import EXE
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD, PROBES, replay, scan


class TollTests(TestCase):
    def test_sparse(self):
        self.assertEqual((len(set(PROBES)), max(PROBES)), (39, 17132))
        self.assertIn(0, scan(VERTICAL))
        self.assertTrue(all(VERTICAL[i] == "1" for i in PROBES[8:]))
        for d in range(101, 17746):
            self.assertTrue(any(60 <= d-i <= 640 for i in PROBES[8:]))
        for i in PROBES:
            changed = VERTICAL[:i]+str(1-int(VERTICAL[i]))+VERTICAL[i+1:]
            self.assertNotIn(0, scan(changed))

    def test_errors(self):
        for program in ([], [(2, 0)], [(0, 2)]):
            with self.assertRaises(ValueError):
                replay(program, 0, 1)
        with self.assertRaises(ValueError):
            replay([(1, 0)], 0, 1, edit=1)


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class TollReplayTests(TestCase):
    def test_repeated(self):
        a = replay([(1, 0)], 1, 3, right="011010")
        self.assertEqual(a.states, (1, None, None, None))
        self.assertEqual(a.alarms, (11235, 80772, 150309))
        b = replay([(1, 0)], 0, 3, edit=1)
        self.assertEqual(b.empty_step, 4)
        self.assertEqual(b.alarms, a.alarms[1:])

    def test_late_exchange(self):
        for d in range(2):
            for edit in (None, 2):
                r = replay([(0, 0), (0, 0), (1, 0)], d, 3, edit=edit)
                self.assertEqual(r.states[:3], (d, 1-d, d))
                late = d ^ (edit == 2)
                self.assertEqual(r.wires, (d, 1-d, late))
                self.assertEqual(r.alarms, (ANCHOR+2*PERIOD,) if late else ())
                self.assertEqual(r.empty_step, 6 if late else None)

    def test_regeneration(self):
        r = replay([(0, 1), (0, 0), (1, 0)], 1, 3, edit=2)
        self.assertEqual(r.states, (1, 0, 1, 0))
        self.assertEqual(r.alarms, ())
