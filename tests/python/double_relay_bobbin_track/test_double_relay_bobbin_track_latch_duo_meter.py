from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.latch_duo_meter.double_relay_bobbin_track_latch_duo_meter import expected, probe, reports, sync
from research.double_relay_bobbin_track.latch_duo_twin.double_relay_bobbin_track_latch_duo_twin import anchor, direct, prepare
from research.flare.first.flare_first import bit


class MeterTests(TestCase):
    def test_rotation(self):
        for q in range(11):
            prefix = [bit(45+39*(q+k)) for k in range(5)]
            self.assertEqual(sync(prefix), q)
            self.assertEqual(expected(q), bit(38+probe(q)+39*q))
        self.assertEqual(sync([1]*5), 0)
        with self.assertRaises(ValueError):
            sync([1, 0, 1])

    def test_reconstruction(self):
        for q in range(11):
            candidates = set()
            for tape in product((0, 1), repeat=8):
                l, r = tape[::2], tape[1::2]
                if any(r[j] and r[j+1] == l[j] for j in range(3)):
                    continue
                if all((l if probe(q+j) == 6 else r)[j] == expected(q+j) for j in range(4)):
                    candidates.add((l[0], r[0]))
            self.assertEqual(candidates, {(bit(44+39*q), bit(45+39*q))})

    def test_unknown_phase(self):
        for shift in range(11):
            self.assertEqual(reports(direct(0, 1, 1, 0, tail="101"), 2200+shift, 1800), [])
            dates = reports(direct(1, 1, 0, 0), 2200+shift, 1800)
            self.assertTrue(dates)
            self.assertGreaterEqual(dates[0], 2205+shift)

    def test_restart(self):
        flip = (6, anchor(4)+8)
        control, retry = prepare(0x451451450), prepare(0x114514515)
        self.assertEqual(reports(control, 0, 1800)[0], 1292)
        self.assertEqual(reports(retry, 0, 1800, flip=flip)[0], 1314)
        for start in (0, 2500, 5001):
            self.assertEqual(reports(control, start, 1800, flip=flip), [])
            self.assertTrue(reports(retry, start, 1800, flip=flip))
        self.assertEqual(reports(control, 1400, 0), [])
        with self.assertRaises(ValueError):
            reports(control, -1, 10)
