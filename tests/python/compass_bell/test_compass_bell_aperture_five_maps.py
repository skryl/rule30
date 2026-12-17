from pathlib import Path
from unittest import TestCase

from research.compass_bell.five.compass_bell_aperture_five_maps import ACTION, CONTROL, IDENTITY, catalog, isolate, rows


class TestBellApertureFiveMaps(TestCase):
    def test_every_map(self):
        self.assertEqual(len(catalog()), 3125)
        for f, script in catalog().items():
            self.assertEqual(len(script), 15)
            self.assertEqual(sum(CONTROL[a][0]+21 for a in script), 370)
            state = IDENTITY
            for a in script:
                state = tuple(ACTION[a][i] for i in state)
            self.assertEqual(state, f)

    def test_table(self):
        root = Path(__file__).resolve().parents[3]
        file = root / "Rule30" / "CompassBellApertureFiveCatalog.lean"
        self.assertIn(rows(), file.read_text())

    def test_isolated(self):
        for f in ((4, 4, 4, 4, 4), (1, 0, 1, 4, 2)):
            self.assertEqual(isolate(f, "python"), f)
