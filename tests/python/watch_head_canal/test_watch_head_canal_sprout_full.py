from unittest import TestCase, skipUnless

from research.watch_head_canal.sprout import watch_head_canal_sprout_strip as strip
from research.watch_head_canal.sprout.watch_head_canal_sprout_full import (
    EXE, INVERSE, K, T, Q, WALL, WORDS, changes, expected, install,
    launch, payload, target, trials,
)


class SproutInstallation(TestCase):
    def test_record(self):
        self.assertEqual(len(set(trials())), 22)
        for w, diagnostic in trials():
            self.assertEqual(payload(w), strip.upper(w))
            self.assertEqual(changes(w, diagnostic),
                             tuple((t, Q+t+j) for t, j in strip.changes(w, diagnostic)))
            if diagnostic:
                self.assertEqual(expected(w, diagnostic), 3411718 if diagnostic == "cross" else None)
            else:
                self.assertEqual(expected(w), strip.TIMES.get(w))
        for w in ("011", "111", "1010", "", "1a1"):
            with self.assertRaises(ValueError):
                payload(w)
        with self.assertRaises(ValueError):
            changes("001", "mark")
        with self.assertRaises(ValueError):
            install("110", -1)

    @skipUnless(EXE.is_file() and INVERSE.is_file(), "build the native runners")
    def test_patch_and_pins(self):
        z, finish = strip.preparation()
        self.assertEqual(int(target(28600)[::-1], 2), finish)
        for w in WORDS:
            _, row = install(w)
            self.assertEqual((row.start, len(row.data), row.left, row.right), (1, 1073690, WALL, "0"))
            self.assertEqual(int(row.data[Q-1-2*T:Q-1][::-1], 2), z)
            self.assertEqual("".join(str(row[Q+j]) for j in (42, 35, 30)), w)

    @skipUnless(EXE.is_file() and INVERSE.is_file(), "build the native runners")
    def test_station_retreat(self):
        for w, edit in trials():
            _, _, j, d, _, hit = launch(w, edit, n=7, preview=True)
            if hit is not None:
                self.assertEqual(hit, T+d+129*(K+7-j))
            self.assertEqual(hit, expected(w, edit, n=7))
        self.assertEqual(launch("110", "mark", backend="scalar", preview=True)[2:4], (0, 4))
        self.assertEqual(launch("010", "birth", preview=True)[2:4], (2, 444))
