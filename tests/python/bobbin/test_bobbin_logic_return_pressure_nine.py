from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_pressure_nine as nine
from research.bobbin.logic_return.bobbin_logic_return_fold import drive


class TestPressureNine(TestCase):
    def test_packets(self):
        for i, t in enumerate(nine.TRACE):
            gain = int(i in nine.GAINS)
            self.assertEqual(drive(t, nine.TOKEN[i % 5]),
                             (nine.TRACE[(i+1) % 25], nine.strip(nine.target(i), gain)))
            self.assertEqual(drive(t, nine.strip(i, 25)), (t, nine.strip(nine.target(i), 5)))

    def test_unique(self):
        for i, cut in enumerate(nine.FOUR[:-1]):
            self.assertEqual(cut.step(), nine.FOUR[i+1])
            options = [j for j, s in enumerate(nine.TRACE)
                       if j % 5 == cut.stop and drive(s, cut.control)[0][:-1] ==
                       nine.TRACE[cut.start][1:]]
            self.assertEqual(options, [cut.choice()])
        self.assertIsNone(nine.FOUR[-1].step())

    def test_widths(self):
        def follows(n):
            for cut in nine.FOUR[:-1]:
                if not cut.accepted(n):
                    return False
                n = nine.count(cut.start+n)-nine.count(cut.start)
            return True

        self.assertEqual([n for n in range(6000) if follows(n)], [2730, 5855])
        self.assertEqual(list(nine.replay(0)), [
            (0, 0, 2730, 134), (9, 104396, 548, 68), (18, 127426, 108, 28),
            (27, 132546, 23, 10), (36, 133638, 5, 0),
        ])
        self.assertEqual(list(nine.replay(2))[-1][2:], (15, 0))

    @skipUnless(which('g++'), 'requires C++17')
    def test_inverse(self):
        src = Path(nine.__file__).with_name('pressure_nine.cpp')
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / 'pressure-nine'
            run(['g++', '-O3', '-std=c++17', '-march=native', str(src), '-o', str(exe)],
                check=True)
            output = run([str(exe), '1'], capture_output=True, check=True, text=True).stdout
            self.assertEqual(output.strip(), ' '.join(map(str, nine.FOUR[-2])))
