import os
from unittest import TestCase, skipUnless

from research import REPO_ROOT
from research.general.complexity import west
from research.general.orbits.orbits import EXE


class WestTest(TestCase):
    def test_projection(self):
        self.assertEqual(len(west.PATTERN), 119)
        self.assertEqual(set(west.PATTERN), set("01ABCD"))
        seed = (REPO_ROOT / "Rule30" / "ComplexityWestSeed.lean").read_text()
        for c in "1ABCD":
            mask = sum((letter == c) << i for i, letter in enumerate(west.PATTERN))
            self.assertIn(f"def mask{c} : Nat := {mask:#x}\n", seed)
        for k, d in enumerate(west.phases()):
            self.assertEqual(west.phases()[d], k)
            row = west.board(k)
            self.assertEqual((row[-1], row[119]), (0, 0))
            for j, i in enumerate(west.TAPS):
                self.assertEqual(west.prefix(k)[0] >> i & 1, k >> j & 1)

    def test_archive(self):
        src = (REPO_ROOT / "Rule30" / "ComplexityWestArchive.lean").read_text()
        numeral = src.split("def archive : Nat :=", 1)[1].split("def part", 1)[0].strip()
        self.assertEqual(west.archive(), numeral)
        self.assertTrue(all(west.columns()[400:]))

    def test_lookup(self):
        self.assertEqual(len(west.locations()), 65536)
        cols = west.columns()
        for table, (i, d) in west.locations().items():
            w = cols[i]
            self.assertEqual(west.decode(((w >> d) | (w << (16-d))) & 65535), table)
        self.assertEqual(west.read(0x6996), (551872, -551466))
        self.assertEqual(west.read(0x6996, 2), (551904, -551498))

    def test_entry(self):
        self.assertTrue(west.replay())

    @skipUnless(EXE.is_file() and os.environ.get("RULE30_WEST") == "1",
                "set RULE30_WEST=1 and build orbit_fast to run the full cone")
    def test_physical(self):
        self.assertTrue(west.replay(full=True))

    def test_errors(self):
        for value in (-1, 16):
            self.assertRaises(ValueError, west.board, value)
        for value in (-1, 65536):
            self.assertRaises(ValueError, west.read, value)
        self.assertRaises(ValueError, west.read, 0, -1)
        self.assertRaises(ValueError, west.following, 1, 0)
