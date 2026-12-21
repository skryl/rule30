from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_cycler_twin_duo as duo


class TestDuoPressure(TestCase):
    @skipUnless(which('g++'), 'requires C++17')
    def test_candidates(self):
        src = Path(duo.__file__).with_name('duo_pressure.cpp')
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / 'duo-pressure'
            run(['g++', '-O3', '-std=c++17', '-march=native', str(src), '-o', str(exe)],
                check=True)
            result = run([str(exe), '5', '12'], capture_output=True, check=True, text=True)
        rows = [row.split() for row in result.stdout.splitlines()]
        self.assertEqual(len(rows), 10)
        self.assertEqual({s for s, _, _, _ in rows if len(s) == 9},
                         {'441100112', '041100123', '141220340', '231230340', '231330301'})
        self.assertEqual([len(s) for s, _, _, _ in rows].count(11), 5)
        for phases, unit, d, output in rows:
            self.assertIn(unit, ('112322', '123221'))
            self.assertEqual(len(output), 5)
            self.assertEqual(d, '1')
            self.assertEqual(duo.block(phases, unit*5), (phases, unit))
            self.assertNotEqual(duo.block(phases, unit)[0], phases)
            p = int(phases[0])
            self.assertEqual(duo.sweep(p, unit), ((p+int(d)) % 5, output))
