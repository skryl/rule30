from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research import REPO_ROOT
from research.coupler.stripe_select import coupler_stripe_select_bank_vote_east_ruler_program_drive_byte as byte
from research.general.orbits.orbits import EXE


class ByteTest(TestCase):
    def test_rotations(self):
        reps = {min(byte.rotate(i, k) for k in range(8)) for i in range(256)}
        self.assertEqual(len(reps), 36)
        self.assertEqual(set(byte.stock()), reps)
        self.assertEqual(len(byte.compile_table()), 256)

    @skipUnless(which("g++"), "needs a C++ compiler")
    def test_columns(self):
        with TemporaryDirectory() as folder:
            executable = Path(folder) / "ruler_byte"
            run(["g++", "-O3", "-std=c++17", REPO_ROOT / "native/ruler_byte.cpp",
                 "-o", executable], check=True)
            self.assertIn("256 programs", byte.regenerate(executable))

    @skipUnless(EXE.is_file(), "build orbit_fast for physical replay")
    def test_repeat(self):
        self.assertEqual(byte.replay()[1:], (1024, 2))
