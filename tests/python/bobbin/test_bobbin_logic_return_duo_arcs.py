from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_cycler_twin_wave as wave
from research.bobbin.logic_return.bobbin_logic_return_cycler_relay import block


class TestDuoArcs(TestCase):
    @skipUnless(which('g++'), 'requires C++17')
    def test_wave(self):
        src = Path(wave.__file__).with_name('duo_arcs.cpp')
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / 'duo-arcs'
            run(['g++', '-O3', '-std=c++17', '-march=native', str(src), '-o', str(exe)],
                check=True)
            result = run([str(exe), '7', '8'], capture_output=True, check=True, text=True)
        lines = result.stdout.splitlines()
        self.assertIn(' '.join(('4212320', '4020320', wave.LEFT, wave.LOOP,
                                '25', wave.PULSE, wave.RIGHT)), lines)
        for row in lines:
            low, high, left, loop, n, pulse, right = row.split()
            s, w = block(low, left)
            self.assertEqual(left, w)
            self.assertEqual(block(s, loop), (s, loop))
            self.assertEqual(block(s, right), (low[1:]+'4', right))
            t, v = block(high, left)
            self.assertTrue(v.startswith('1'))
            self.assertEqual(block(t, loop*int(n))[0], t)
            self.assertEqual(block(t, pulse+right)[0][:-1], high[1:])
