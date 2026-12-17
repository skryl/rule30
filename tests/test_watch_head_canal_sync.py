from unittest import TestCase

from research.general.rule30.rule30 import words
from research.watch_head_canal.sync.watch_head_canal_sync import patch, replay, times, verify


class Sync(TestCase):
    def test_boundary(self):
        for w in words(7):
            expected = w.index("1")+1 if "1" in w else len(w)
            visits = verify(w)
            self.assertEqual([v.tick for v in visits], list(times(len(w)))[:expected])
            self.assertEqual([v.command for v in visits], list(range(1, expected*2, 2)))
            self.assertEqual([v.writes for v in visits], list(range(1, expected+1)))
            self.assertEqual("".join(v.bit for v in visits), w[:expected])

    def test_singletons(self):
        w = "010100"*20
        blank = patch("0"*len(w))
        cells = patch(w)
        self.assertEqual(list(cells), list(blank))
        self.assertEqual("".join(str(v ^ blank[x]) for x, v in cells.items()), w)
        self.assertEqual(verify("0"*100+"1")[-1].command, 201)

    def test_full_delay(self):
        for b in "01":
            self.assertEqual(replay(b)[1], 6682 if b == "1" else None)
            for t in (0, 1, 5000, 6681):
                self.assertEqual(replay(b, t)[1], 6682 if b == "0" else None)

    def test_reject(self):
        with self.assertRaises(ValueError):
            verify("a")
        with self.assertRaises(ValueError):
            replay("01")
