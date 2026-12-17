from research import REPO_ROOT
import re
import unittest
from pathlib import Path

from research.watch_head_canal.refrain import watch_head_canal_refrain as m


class Refrain(unittest.TestCase):
    def test_source(self):
        self.assertEqual(m.commands(), ((0, "1"), (170, "0110"), (182, "110"),
                                        (2878, "100110"), (45902, "001100110"),
                                        (45998, "01100110")))
        compact = [w for _, w in m.PROGRAM.states("1", 257)]
        standard = [w for _, w in m.SIREN.states("1000", 260)]
        self.assertEqual(compact[1:], standard[4:])
        self.assertEqual(compact[257], m.FLAG*65)
        self.assertEqual([w for _, w in m.PROGRAM.states("0", 1)], ["0", ""])

    def test_contacts(self):
        self.assertEqual(m.changes(1, m.FLAG), ())
        self.assertEqual(m.changes(1, "1001"),
                         tuple((2878, m.Q+2878+j) for j in (23, 16, 15, 12)))
        self.assertEqual(m.changes(1, "182:29", 3), ((182, m.Q+3*41+182+29),))
        self.assertEqual(len(set(m.changes(1, w) for w in m.WORDS)), 16)

    def test_invalid(self):
        for a, edit, n in ((0, "0110", 0), (2, None, 0), (1, "182:30", 0),
                           (1, "011", 0), (1, None, -1)):
            with self.assertRaises(ValueError):
                m.changes(a, edit, n)

    @unittest.skipUnless(m.INVERSE.is_file(), "make preload_fast")
    def test_full_installation(self):
        _, row = m.install(1)
        _, control = m.install(0)
        _, preview = m.install(1, preview=True)
        self.assertEqual((row.start, row.left, row.right), (1, m.WALL, "0"))
        self.assertEqual(len(row.data), 495097)
        self.assertEqual(row.data[-len(preview.data):], preview.data)
        self.assertEqual([i for i in range(len(row.data)) if row.data[i] != control.data[i]],
                         [m.Q+32-1])
        file = REPO_ROOT/"Rule30"/"WatchHeadCanalRefrain.lean"
        x = re.search(r"^def initial : Nat := forkNat% (0x[0-9a-f]+)$", file.read_text(), re.M)
        self.assertEqual(int(x.group(1), 16), int(preview.data[::-1], 2))

    @unittest.skipUnless(m.EXE.is_file() and m.INVERSE.is_file(), "make orbit_fast preload_fast")
    def test_all_assignments(self):
        for a, edit in m.trials():
            with self.subTest(a=a, edit=edit):
                result = m.launch(a, edit, preview=True)
                self.assertEqual(result.first_pair,
                                 m.REPORT if a and edit in (None, "0110") else None)
                if result.first_pair:
                    self.assertEqual((result.retreat, result.delay), (1, 139))
                scalar = m.launch(a, edit, backend="scalar", preview=True)
                self.assertEqual(result[2:], scalar[2:])

    @unittest.skipUnless(m.EXE.is_file() and m.INVERSE.is_file(), "make orbit_fast preload_fast")
    def test_extra(self):
        self.assertEqual(m.launch(1, n=7).first_pair, m.REPORT+7*129)
        self.assertIsNone(m.launch(0, n=7).first_pair)
        self.assertIsNone(m.launch(1, "0010", 7).first_pair)


if __name__ == "__main__":
    unittest.main()
