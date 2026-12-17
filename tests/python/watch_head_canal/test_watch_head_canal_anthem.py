import unittest

from research.watch_head_canal.anthem.watch_head_canal_anthem import ALL, NEGATIVE, POSITIVE, raw, replay


class AnthemTests(unittest.TestCase):
    def test_actual(self):
        raw()
        self.assertEqual(NEGATIVE ^ POSITIVE, 1 << 48)
        for n in (0, 1, 2, 13, 26):
            self.assertEqual(replay(n), ("111111", (), 1442+129*n, None))
            self.assertEqual(replay(n, "0"), ("001111", (), None, 377))

    def test_diagnostics(self):
        for b in ALL:
            run = replay(1, b[0], tests=b[1:])
            self.assertEqual(run.assigned, b)
            self.assertEqual(run.first_loss is not None, b == "111111")
            self.assertEqual(bool(run.edits), b not in ("111111", "001111"))
            cut = replay(1, b[0], tests=b[1:], pin=0)
            mute = replay(1, b[0], tests=b[1:], pin=1)
            self.assertEqual(cut.first_loss, 1571)
            self.assertIsNotNone(mute.lock)

    def test_replaced_tail(self):
        for b in ALL:
            run = replay(0, b[0], tests=b[1:], east=lambda t: (2**16-1)*(t % 2))
            self.assertEqual(run.first_loss is not None, b == "111111")
        for a in ("0", "1"):
            for v in (0, 2**1024-1):
                run = replay(13, a, east=lambda _: v)
                self.assertEqual(run.first_loss, 3119 if a == "1" else None)

    def test_bad_input(self):
        for n, a, kwargs in ((-1, "1", {}), (1, "01", {}), (1, "1", {"tests": "1111"}),
                             (0, "1", {"pin": 1}), (1, "1", {"pin": 2})):
            with self.assertRaises(ValueError):
                replay(n, a, **kwargs)


if __name__ == "__main__":
    unittest.main()
