import unittest

from research.watch_head_canal.solo_choice import watch_head_canal_solo_choice as choice


class ChoiceTests(unittest.TestCase):
    def test_delay_codes(self):
        self.assertEqual(sum(map(choice.postpone, range(512))), 13)
        with self.assertRaises(ValueError):
            choice.postpone(512)
        with self.assertRaises(ValueError):
            choice.replay(0, 0, edit="advance")
        with self.assertRaises(ValueError):
            choice.replay(1, 18, edit="advance")

    @unittest.skipUnless(choice.EXE.is_file(), "make orbit_fast")
    def test_all(self):
        for s in range(512):
            for b in (0, 1):
                r = choice.replay(b, s, suffix="0011101"*181)
                self.assertEqual(r.alarm, None if b else 671 if choice.postpone(s) else 645)

    @unittest.skipUnless(choice.EXE.is_file(), "make orbit_fast")
    def test_override(self):
        for s in (0, 4, 18, 50, 82, 511):
            for b in (0, 1):
                for backend in ("scalar", "auto"):
                    r = choice.replay(b, s, backend=backend, edit="inhibit")
                    self.assertEqual(r.alarm, 645 if b else None)

    @unittest.skipUnless(choice.EXE.is_file(), "make orbit_fast")
    def test_advance(self):
        for s in range(512):
            if choice.postpone(s):
                r = choice.replay(0, s, backend="scalar", edit="advance")
                self.assertEqual((r.pins, r.slots, r.alarm), ("00", "miss send", 645))

    @unittest.skipUnless(choice.EXE.is_file(), "make orbit_fast")
    def test_routes(self):
        for site in range(137, 156):
            for s in (0, 18):
                a = choice.replay(0, s, site, suffix="1"*230)
                b = choice.replay(1, s, site, suffix="0"*115)
                self.assertIsNotNone(a.alarm)
                self.assertIsNone(b.alarm)


if __name__ == "__main__":
    unittest.main()
