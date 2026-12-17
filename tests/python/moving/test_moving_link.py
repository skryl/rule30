from pathlib import Path
import re
from unittest import TestCase, skipUnless

from research.moving.link.moving_link import locks, replay, sharp
from research.general.orbits.orbits import EXE


class MovingLink(TestCase):
    def test_closed_sets(self):
        safe = Path(__file__).resolve().parents[3] / "Rule30" / "WatchHeadCanalSafe.lean"
        pairs = [(int(p), int(z))
                 for p, zs in re.findall(r"\| (\d+) => \[([\d,]+)\]", safe.read_text())
                 for z in zs.split(",")]
        self.assertEqual(len(pairs), 236)
        self.assertEqual(list(locks()), pairs)

    def test_sharp(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "MovingLinkSharp.lean"
        triples = re.findall(r"=> \((\d+),(\d+),(\d+)\)", path.read_text())
        self.assertEqual(sharp(), tuple(tuple(map(int, triple)) for triple in triples))

    def test_witnesses(self):
        for p, z, _ in sharp():
            self.assertLessEqual(replay(p, z, "python", "10101")[1], 77)

    @skipUnless(EXE.is_file(), "make orbit_fast")
    def test_native(self):
        for p, z in locks():
            mode, first = replay(p, z)
            self.assertNotEqual(mode, "python")
            self.assertLessEqual(first, 77)
