from pathlib import Path
from unittest import TestCase

from research.flare.first.flare_first import ROOT, bit, certificates, installs, replay, route
from research.general.orbits.orbits import first


class FirstChange(TestCase):
    def test_certificates(self):
        for table, name, total in zip(certificates(), ("Paths", "Examples"), (48, 95)):
            self.assertEqual(len(table), total)
            source = Path(ROOT, "Rule30", f"FlareFirst{name}.lean").read_text()
            entries = [s for s in source.splitlines() if s.startswith("  | ") and s.split()[1].isdigit()]
            self.assertEqual(table, entries)

    def test_one_period(self):
        # Include the first allowed contact at site 13. Replay every tick
        # starting at zero, without consulting a command or a strobe.
        counts = {1: 0, 2: 0}
        for site in range(13, 156):
            digits = list(replay(site, "01101"))
            counts[len(digits)] += 1
            rows = list(installs(site, "01101"))
            for row, tick, exact in rows:
                self.assertEqual(int(row.data[0]), 1-bit(38+site))
                self.assertEqual(int(row.left[0]), bit(37+site))
                # The horizontal detector follows the missing high one tick later.
                _, hit = first(row, "0011", tick + int(exact), site=-2)
                self.assertEqual(hit, tick+1 if exact else None)
            if len(rows) == 2:
                a, b = [row.data for row, _, _ in rows]
                self.assertEqual(len(a), 44)
                self.assertEqual([j for j in range(44) if a[j] != b[j]], [1])
                self.assertEqual(digits[1][2]-digits[0][2], 11)
        self.assertEqual(counts, {1: 48, 2: 95})

    def test_translation_and_eastern_noise(self):
        for site in range(13, 156):
            path = route((38+site) % 143)
            if path is None:
                continue
            _, _, a, _ = next(replay(site, "0"))
            _, _, b, _ = next(replay(site+143, "10100111"))
            self.assertEqual(a, 2*site+path[0]-1)
            self.assertEqual(b-a, 286)

    def test_reference(self):
        for site in (13, 14, 18, 63, 87, 127, 155):
            modes = (list(replay(site, "1", backend)) for backend in ("python", "auto"))
            left, right = modes
            self.assertEqual([r[1:] for r in left], [r[1:] for r in right])

    def test_examples(self):
        self.assertEqual([r[2:] for r in replay(63)], [(149, True), (160, False)])
        self.assertEqual(next(replay(597))[2:], (1194, True))
        with self.assertRaises(ValueError):
            list(installs(12))
