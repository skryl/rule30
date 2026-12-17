"""Larch transmitter, dormant aperture and all arrival samples."""

import unittest
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.larch.hidden_tile_larch import BEAT, DATE, SIZE, idle, install, replay, replay_idle
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class Limits(unittest.TestCase):
    def test_parameters(self):
        with self.assertRaises(ValueError):
            install(2)
        with self.assertRaises(ValueError):
            install(0, -1)
        for w in (1, SIZE+1):
            with self.assertRaises(ValueError):
                idle(w)


@unittest.skipUnless(all(a.is_file() for a in (EXE, PIN, PRELOAD)),
                     "needs hidden_tile_pin, preload_fast and orbit_fast")
class Gate(unittest.TestCase):
    def test_idle(self):
        self.assertTrue(replay_idle())
        self.assertEqual(len(idle().data), SIZE-1)

    def test_inputs(self):
        a, b = install(0), install(1)
        self.assertEqual(a.data[:-2], b.data[:-2])
        self.assertEqual((a.data[-2:], b.data[-2:]), ("01", "11"))
        self.assertEqual(a.data[:3], "".join(str(idle(2)[i]) for i in range(-2, 1)))
        self.assertEqual(len(a.data), 192625)

    def test_reception(self):
        for b in (0, 1):
            r = replay(b)
            self.assertEqual(r.first_tick, 162086 if b else 202890)
            self.assertEqual(DATE+BEAT*r.prior_pulses, r.first_tick)
            self.assertEqual((r.alarm, r.final_pulse), (bool(b), 1-b))

    def test_interventions(self):
        for v, site in (("writer", (8642, 184663)), ("child", (8740, 184756))):
            r = replay(veto=v)
            self.assertEqual((r.writer, r.flips), (1, (site,)))
            self.assertEqual((r.first_tick, r.alarm, r.final_pulse), (202890, False, 1))


if __name__ == "__main__":
    unittest.main()
