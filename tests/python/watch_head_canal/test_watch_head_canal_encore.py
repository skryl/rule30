from research import REPO_ROOT
import re
import unittest
from pathlib import Path

from research.watch_head_canal.encore import watch_head_canal_encore as m


class Encore(unittest.TestCase):
    def test_source(self):
        for mode in m.MODES:
            self.assertEqual(m.commands(mode), ((0, "1"), (18, "1"), (358, "0110"),
                                                (382, "110"), (5774, "100110"),
                                                (91822, "001100110"), (92014, "01100110")))
        compact = [w for _, w in m.PROGRAM.states("1", 257)]
        standard = [w for _, w in m.SIREN.states("1000", 264)]
        self.assertEqual(compact[1:], standard[8:])
        self.assertEqual(standard[4], "1000")
        self.assertEqual(standard[5], "0000110")
        self.assertEqual(standard[-1], m.FLAG*65)

    def test_physical_words(self):
        self.assertEqual(m.CONTACTS["direct", 1][2][2:6], "0110")
        self.assertEqual(m.CONTACTS["miss", 1][2][2:6], "1010")
        for mode in m.MODES:
            self.assertEqual(m.CONTACTS[mode, 1][-1][6:], m.FLAG)
            self.assertEqual(m.changes(mode, 1, m.FLAG), ())
            self.assertEqual(len(set(m.changes(mode, 1, w) for w in m.WORDS)), 16)
            self.assertEqual(m.changes(mode, 1, "mark"), ((18, m.Q+47),))
            self.assertEqual(m.changes(mode, 1, "read"), ((382, m.Q+405),))
            self.assertTrue(m.changes(mode, 0, "forge"))

    def test_invalid(self):
        for a, edit, n in ((0, "0110", 0), (2, None, 0), (1, "forge", 0),
                           (0, "read", 0), (1, "011", 0), (1, None, -1)):
            with self.assertRaises(ValueError):
                m.changes("miss", a, edit, n)

    @unittest.skipUnless(m.INVERSE.is_file(), "make preload_fast")
    def test_shared_west(self):
        _, ref = m.install("direct", 1)
        self.assertEqual((ref.start, len(ref.data)), (1, 1048968))
        for mode in m.MODES:
            _, row = m.install(mode, 1)
            _, control = m.install(mode, 0)
            self.assertEqual(row.data[:-41], ref.data[:-41])
            self.assertEqual([i for i in range(len(row.data)) if row.data[i] != control.data[i]],
                             [m.Q+31-1])
        _, preview = m.install("direct", 1, preview=True)
        self.assertEqual(ref.data[-len(preview.data):], preview.data)
        file = REPO_ROOT/"Rule30"/"WatchHeadCanalEncore.lean"
        x = re.search(r"^def initial : Nat := forkNat% (0x[0-9a-f]+)$", file.read_text(), re.M)
        self.assertEqual(int(x.group(1), 16), int(preview.data[::-1], 2))

    @unittest.skipUnless(m.EXE.is_file() and m.INVERSE.is_file(), "make orbit_fast preload_fast")
    def test_every_history(self):
        for mode in m.MODES:
            trials = list(m.trials(mode))
            self.assertEqual(len(trials), 21)
            for job in trials:
                with self.subTest(job=job):
                    result = m.launch(*job, preview=True)
                    self.assertEqual(result.first_pair, m.REPORT if job[1:] == (1, None) else None)
                    if result.first_pair:
                        self.assertEqual((result.retreat, result.delay), (1, 175))
                    scalar = m.launch(*job, backend="scalar", preview=True)
                    self.assertEqual(result[2:], scalar[2:])

    @unittest.skipUnless(m.EXE.is_file() and m.INVERSE.is_file(), "make orbit_fast preload_fast")
    def test_extra(self):
        self.assertEqual(m.launch("miss", 1, n=8).first_pair, m.REPORT+8*129)
        self.assertIsNone(m.launch("direct", 0, "forge", 8).first_pair)
        self.assertIsNone(m.launch("miss", 1, "1010", 8).first_pair)


if __name__ == "__main__":
    unittest.main()
