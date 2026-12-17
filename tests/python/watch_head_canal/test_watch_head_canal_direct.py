from unittest import TestCase

from research.watch_head_canal.direct.watch_head_canal_direct import PLANS, install, replay


class Direct(TestCase):
    def test_one_cell(self):
        for mode, pin in (("prior", 3740), ("child", 963)):
            a, b = [int(install(mode, 0, x).data[::-1], 2) for x in (1, 0)]
            self.assertEqual(a ^ b, 1 << (pin-1))

    def test_ordinary(self):
        for mode, t, point, first in (("prior", 514, 4254, 13856),
                                      ("child", 98, 1056, 3378)):
            for b in (0, 1):
                for edit in (False, True):
                    result = replay(mode, 0, b, edit)[1]
                    self.assertEqual(result.tap, (t, point, b or int(mode == "child")))
                    self.assertEqual(result.first, first if b and not edit else None)

    def test_additional_station(self):
        for mode in PLANS:
            a = replay(mode, 0, 1)[1]
            b = replay(mode, 1, 1)[1]
            self.assertEqual(a.first+129, b.first)
            self.assertIsNone(replay(mode, 1, 0)[1].first)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            install("child", 0, 2)
