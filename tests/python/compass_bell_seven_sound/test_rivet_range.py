from pathlib import Path
import os
import shlex
from shutil import which
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import unittest

from research.compass_bell_seven_sound.rivet_range.rivet_range import locate, observe


class RangeTest(unittest.TestCase):
    def test_addresses_and_phases(self):
        for j in range(26):
            a = (7*j*j) % 290 if j < 25 else 300
            _, result = observe(a, 52+j, 300, mute=bool(j % 2))
            self.assertEqual(result, (a, j))
        self.assertEqual(observe(165, 907, 224, mute=True)[1], (165, 23))
        self.assertEqual(observe(0, 0, 0, backend="python")[1], (0, 0))

    def test_bad_movies(self):
        for words in (["00"]*6514, ["00"]*6515, ["02"]*6520):
            with self.assertRaises(ValueError):
                locate(words)
        with self.assertRaises(ValueError):
            observe(100, 0, 99)

    def test_temporal_extensions(self):
        command = shlex.split(os.environ.get("CXX") or "c++")
        if not which(command[0]):
            self.skipTest("C++ compiler unavailable")
        with TemporaryDirectory() as temp:
            exe = Path(temp)/"extend"
            src = Path(__file__).resolve().parents[3]/"native/rivet_range.cpp"
            run([*command, "-std=c++17", "-O3", str(src), "-o", str(exe)], check=True)
            raw = check_output([str(exe)], text=True).splitlines()
            self.assertEqual(raw[:2], ["1 10980 10980", "2 508 11488"])
            self.assertEqual(raw[-2:], ["113 80 3624248", "114 0 3624248"])
