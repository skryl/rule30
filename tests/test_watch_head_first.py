from itertools import product
from unittest import TestCase, skipUnless

from research.compass_queue.overview.compass_queue import evolve
from research.general.orbits.orbits import EXE, sample
from research.watch_head.first.watch_head_first import (EDITS, HEADER, INPUTS, PERIOD, check_writes, install,
                              reference, replay)
from research.watch_head.siren.watch_head_siren import LEFT


class FirstMark(TestCase):
    def test_coverage(self):
        self.assertEqual(INPUTS, tuple("".join(w) for i in range(3) for w in product("01", repeat=i)))
        self.assertEqual(list(map(reference, INPUTS)), [None, None, 196, None, 12, 14180, 1540])
        for word in ["2", "10?", "111"]:
            with self.assertRaises(ValueError):
                install(word)
        with self.assertRaises(ValueError):
            replay("0", "write")

    def test_common_wall_and_header(self):
        seeds = [install(w) for w in INPUTS]
        self.assertEqual(len({s.data for s in seeds}), 7)
        self.assertEqual(len({s.data[:45] for s in seeds}), 1)
        for s in seeds:
            self.assertEqual((s.start, len(s.data), s.left, s.right), (1, 68, LEFT, "0"))
            self.assertEqual(len(s.left), 155)
            _, headers = sample(s, [(n*PERIOD-1, 63+n*PERIOD-1, 6) for n in range(1, 8)])
            self.assertTrue(all(int(h[::-1], 2) == HEADER for h in headers))
        self.assertEqual(evolve(HEADER, PERIOD), HEADER)

    def test_every_tick(self):
        rows = [replay(w)[1] for w in INPUTS]
        self.assertEqual([r.raw for r in rows], [2379, 219, 319, 119, 1379, 14539, 2399])
        self.assertEqual([r.first for r in rows], [None, None, 15390, None, 1630, 18260, 4370])
        self.assertEqual([r.safe for r in rows], [6060, 3980, None, 1120, None, None, None])

    def test_taps(self):
        self.assertEqual(list(check_writes()), [
            ("1", 196, 249, 0), ("10", 1540, 1586, 1), ("10", 14180, 14217, 0)])

    def test_diagnostics(self):
        rows = [replay(w, edit)[1] for edit, (w, _, _) in EDITS.items()]
        self.assertEqual([r.first for r in rows], [None, None, None, 18260])
        self.assertEqual([r.safe for r in rows], [2710, 8900, 8380, None])
        self.assertEqual(rows[0].raw, 319)

    @skipUnless(EXE.is_file(), "make orbit_fast")
    def test_scalar_and_native(self):
        for w in INPUTS:
            self.assertEqual(replay(w, backend="scalar")[1], replay(w)[1])
