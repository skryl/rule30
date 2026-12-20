"""Stationary scans from tick zero, with single-site interventions."""

import unittest

from research.general.lamp_stop import borrow_dock as dock
from research.general.lamp_stop.borrow import fit
from research.general.lamp_stop.borrow_script import Op, Sub
from research.hidden_tile.restart.hidden_tile_restart import PIN


@unittest.skipUnless(dock.EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Landing(unittest.TestCase):
    def test_native_installer_equals_diagonal(self):
        d = 1
        row = dock.install(())
        self.assertEqual(row.start, dock.limit(d))
        n = (dock.origin(d)-row.start+1)//2
        west = fit(tuple(f"{z:02b}" for z in dock.post(d, n)))
        self.assertEqual(west[-(dock.origin(d)-row.start):], row.data[:-2])
        self.assertEqual((row[row.start-1], row[row.start-2]), (0, 1))
        self.assertEqual(dock.post(d, 1024)[:1023], dock.post(d, 1023))

    def test_all_ticks(self):
        jobs = (Sub("000"), Op(7, 1), Sub("0000"))
        d = 1+sum(job.ticks() for job in jobs)
        idle = dock.install(jobs, 0)
        active = dock.install(jobs, 1)
        self.assertEqual(idle.data[:-1], active.data[:-1])
        self.assertNotEqual(idle.data[-1], active.data[-1])
        for g, control, literal, result in [
            (1, None, None, 0), (0, None, None, 1), (1, 1, None, 1), (1, None, 1, 1),
        ]:
            _, t, states, hits = dock.replay(jobs, g, flip_control=control, flip_literal=literal)
            self.assertEqual(t, 0)
            self.assertEqual(states, (g, g, result, result))
            self.assertEqual(hits, (dock.date(d),)*result)
