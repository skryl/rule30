"""Clock-independent loss of the empty-control simplification."""

from itertools import product
from pathlib import Path
from shutil import which
import subprocess
from tempfile import TemporaryDirectory
import unittest

from research import REPO_ROOT
from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT
from research.bobbin.logic_return.bobbin_logic_return_tail_pulse import (
    advance, check, counts, row, shift,
)


class Pulse(unittest.TestCase):
    def test_only_path(self):
        report = check()
        self.assertEqual(report.explored, 126)
        self.assertEqual(report.contacts, ('040', '042', '424', '1402'))
        self.assertEqual(report.history, '34034')
        self.assertEqual((report.divider, report.multiplier), ('412444044010121240', '124'))
        self.assertEqual(report.period, 15)
        x, y = report.divider, report.multiplier
        for _ in range(90):
            for p in range(5):
                a, b = row(p, x), row(p, y)
                self.assertNotEqual(b, '22222')
                self.assertEqual(a.count('3') % 5 == b.count('3') % 5 == 0, p == 4)
            x, y = row(4, x), row(4, y)
        self.assertEqual(counts(x), counts(report.divider))
        self.assertEqual(counts(y), counts(report.multiplier))
        self.assertGreater(len(x), len(report.divider))

    def test_terminal_suffix(self):
        self.assertEqual(row(3, UNIT*5), '3412401341230134023012402')
        self.assertTrue(row(3, UNIT*5).endswith('2'))

    def test_count_rule(self):
        for d in range(5):
            for w in product('0124', repeat=d):
                s = ''.join(w)
                self.assertEqual(counts(row(4, s)), advance(counts(s)))
                for p in range(5):
                    self.assertEqual(row(p, s).count('3') % 5, shift(counts(s), p))

    @unittest.skipUnless(which('g++'), 'requires C++17')
    def test_small_graph(self):
        # At width six, a newly shifted input would need at least 25
        # emitted highs and no fifth power is reachable from a singleton.
        # Independently enumerate all ordinary words modulo translation.
        words = ['0']
        for source in words:
            for p in range(5):
                w = ''.join(str((int(c)+p) % 5) for c in source)
                if w.count('3') % 5:
                    continue
                image = row(0, w)
                if not 1 <= len(image) <= 6:
                    continue
                canon = ''.join(str((int(c)-int(image[0])) % 5) for c in image)
                if canon not in words:
                    words.append(canon)
        with TemporaryDirectory() as tmp:
            src = REPO_ROOT / 'research' / 'bobbin' / 'logic_return' / 'tail_pulse.cpp'
            runner = Path(tmp)/'pulse'
            subprocess.run(['g++', '-std=c++17', '-O3', str(src), '-o', str(runner)], check=True)
            out = subprocess.run([str(runner), '6'], text=True, capture_output=True,
                                 check=True).stdout.splitlines()
        self.assertEqual(len(words), 139)
        for line in out[:2]:
            self.assertIn(f'explored {len(words)} kept 37 transitions 74 special 0', line)
        self.assertEqual(out[2], 'joint states 602 transitions 864 components 274 pop 0 push 0 both 0')


if __name__ == '__main__':
    unittest.main()
