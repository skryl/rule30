from itertools import product
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research import REPO_ROOT
from research.coupler.stripe_select import coupler_stripe_select_bank_vote_east_ruler_program_drive_return_selector as selector
from research.general.orbits.orbits import EXE


class SelectorTest(TestCase):
    def test_single_pins(self):
        base = selector.panel(0, 0, 0, 0, 0)
        for k, site in enumerate((-15, -16, -29, -32, -33, -34, -35)):
            row = selector.panel(*(int(i == k) for i in range(7)))
            self.assertEqual([i for i in range(-35, 1) if row[i] != base[i]], [site])

    @skipUnless(EXE.is_file() and which("g++"), "build orbit_fast and install g++")
    def test_search(self):
        with TemporaryDirectory() as folder:
            exe = Path(folder)/"selector"
            run(["g++", "-O3", "-std=c++17", REPO_ROOT / "native/ruler_selector.cpp",
                 "-o", exe], check=True)
            self.assertEqual(selector.discover(exe)[1], [(2048, 3036, 29, 32, 2240)])

    @skipUnless(EXE.is_file(), "build orbit_fast to replay three periods")
    def test_repetition(self):
        self.assertEqual(selector.check_selector()[1:], (128, 3, 7))

    @skipUnless(EXE.is_file(), "build orbit_fast to replay the 12-rank load")
    def test_pairs(self):
        _, sites = selector.check_bank(list(product(range(2), repeat=2)))
        self.assertEqual(sites, [-15, -16, -24, -25, -27, -29, -33, -36, -38, -41, -45, -47])

    @skipUnless(EXE.is_file(), "build orbit_fast for the downstream selector")
    def test_routing(self):
        self.assertEqual(selector.check_routing()[1:],
                         (64, 5, list(product(range(2), repeat=2))))

    @skipUnless(EXE.is_file(), "build orbit_fast for rank 13")
    def test_path(self):
        _, ray, samples = selector.check_path()
        self.assertEqual(ray, -45)
        self.assertEqual(samples, [[(13, 0, 0), (12, 1, 1), (13, 1, 1)],
                                   [(13, 1, 1), (12, 0, 0), (13, 0, 0)]])
