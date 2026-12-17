import unittest

from research.watch_head_canal.overview.watch_head_canal import verify_safe
from research.watch_head_canal.needle.watch_head_canal_needle import BASE, EDITS, WORDS, commands, install, replay, walk


class NeedleTest(unittest.TestCase):
    def test_layout(self):
        for w in WORDS:
            x = install(w)
            self.assertEqual(x.bit_length(), 51)
            self.assertEqual(x >> 49, 2)
            self.assertEqual(walk(x, 2) >> 49, 2)
            self.assertEqual((x ^ BASE) & ~((1 << 43) | (1 << 41) | (1 << 39)), 0)
        self.assertEqual(len({install(w) for w in WORDS}), 7)
        for w in ("x", "000"):
            with self.assertRaises(ValueError):
                install(w)

    def test_generation(self):
        self.assertEqual(list(commands("10")), [
            (0, 0, "10", 44, 1), (82, 1, "001", 124, 0),
            (94, 0, "01", 135, 0), (118, 1, "1", 155, 1)])
        self.assertEqual(list(commands("1")), [(0, 0, "1", 44, 1), (42, 1, "01", 84, 1)])

    def test_first_break(self):
        verify_safe()
        for w, result in zip(WORDS, [156, 208, 403, 364, -311, -1065, -493]):
            a = replay(w)
            marked = any(c.phase and c.tape[0] == "1" for c in commands(w))
            self.assertEqual(a.first_loss is not None, marked)
            if marked:
                self.assertEqual(a.first_loss, -result)
                self.assertEqual(a.request, 17+13*a.misses)
            else:
                self.assertEqual(a.lock, result)

    def test_edits(self):
        for w, edits in EDITS.items():
            for p in edits:
                a = replay(w, p)
                if w == "1":
                    self.assertEqual(a.first_loss, 649)
                else:
                    self.assertIsNotNone(a.lock)
                    self.assertIsNone(a.first_loss)

    def test_attempt_bounds(self):
        with self.assertRaises(ValueError):
            replay("10", limit=100)
        with self.assertRaises(ValueError):
            replay("10", (118, 156))
