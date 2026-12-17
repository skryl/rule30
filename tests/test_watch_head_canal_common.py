from pathlib import Path
from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.watch_head_canal.common.watch_head_canal_common import COPY, MAIN, install, paths, replay, request


class Common(TestCase):
    def test_single_site(self):
        for n in (0, 1, 13):
            x, y = (install(n, w) for w in ("000", "001"))
            self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
            self.assertEqual(int(x.data[::-1], 2) ^ int(y.data[::-1], 2), 1 << 37)
            self.assertEqual(list(MAIN.states("001", 3))[2], (2, "1"))
            self.assertEqual(list(COPY.states("001", 4))[3], (1, "1"))
            b = 41*n
            for a, row in enumerate((x, y)):
                _, records = sample(row, [(54, b+92, 1)], "python")
                self.assertEqual(records[0], str(1-a))

    def test_closure(self):
        file = Path(__file__).resolve().parents[1] / "Rule30" / "WatchHeadCanalProbe.lean"
        text = file.read_text()
        rows = list(paths())
        self.assertEqual(len(rows), 22)
        for branch, i, values in rows:
            item = f"| {str(branch).lower()}, {i} => [" + ",".join(map(str, values)) + "]"
            self.assertIn(item, text)

    def test_all_four(self):
        for n in (0, 1, 13):
            actual = {}
            for word in ("000", "001"):
                for pin in (0, 1):
                    x = replay(n, word, pin, "python")[1]
                    self.assertEqual(x.edited, pin == int(word[2]))
                    self.assertEqual(x.first, None if pin else 505+129*n)
                    self.assertEqual(x.locked, bool(pin))
                    self.assertEqual(len(x.samples), 39)
                    self.assertEqual(x.samples[-1], 251 if pin else 67)
                    self.assertEqual(x.samples, actual.setdefault(pin, x.samples))
            self.assertEqual(actual[0][:34], actual[1][:34])
            self.assertNotEqual(actual[0][34], actual[1][34])
            self.assertEqual(set(actual[1]), {123, 251})

    def test_stationary_probe(self):
        for m in (0, 1, 2):
            k = 38+129*m
            for word in ("000", "001"):
                _, rows = sample(install(13*m, word), [(4+13*i, 1, 8) for i in range(k+1)],
                                 "python")
                for i, value in enumerate(rows):
                    z = int(value[::-1], 2)
                    self.assertEqual(z % 8, 3)
                    self.assertEqual(request(z), i == k and word == "001")

    @skipUnless(EXE.is_file(), "native replay")
    def test_backends(self):
        for n in (0, 13, 46):
            for word in ("000", "001"):
                for pin in (0, 1):
                    x = replay(n, word, pin, "scalar")[1]
                    self.assertEqual(replay(n, word, pin)[1], x)

    def test_domain(self):
        for word in ("", "00", "01", "101", "00a"):
            with self.assertRaises(ValueError):
                install(1, word)
        with self.assertRaises(ValueError):
            replay(1, "000", 2)
