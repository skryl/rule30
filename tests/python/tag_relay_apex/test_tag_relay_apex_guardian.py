import re
import unittest
from pathlib import Path

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_receiver.hidden_tile_holly_receiver import step, stock
from research.tag_relay_apex.guardian.tag_relay_apex_guardian import PERIOD, controls, replay
from research.tag_relay_apex.siren_retry.tag_relay_apex_siren_retry import certificate


class Guardian(unittest.TestCase):
    def test_rejoin_phase_six(self):
        z = certificate()["raw"] & ~(6 << 1428)
        self.assertEqual(z >> 1428 & 15, 0)
        for t in range(14):
            self.assertEqual(z >> (1421-t) & 1, stock(95-1643+11*1494+10*t, 1))
            z = step(z)
        target = stock(95-3064+11*1508, 1424) ^ (1 << 1422)
        self.assertEqual(z & ((1 << 1424)-1), target)

    def test_landing_certificates(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "TagRelayApexGuardianLand.lean"
        source = path.read_text()
        face, edges, table, paths = controls()
        self.assertEqual(PERIOD, 17122)
        self.assertEqual(len(face), 369)
        self.assertEqual("".join(format(i, "x") for i in table), "959b3553991315c1")
        data = {"patch": int(face[::-1], 2), "edges": sum(v << (2*t) for t, v in enumerate(edges))}
        data.update({f"path{i}": p for i, p in enumerate(paths)})
        for key, result in data.items():
            digits = re.search(r"def " + key + r" : Nat := (0x[0-9a-f]+)", source)
            self.assertEqual(result, int(digits.group(1), 16), key)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("1", 3, nick=[1], blank=[1])
        with self.assertRaises(ValueError):
            replay("1", 3, blank=[3])

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_regeneration(self):
        a = replay("1", 7, blank=range(5), nick=[5], right="1110101")
        self.assertEqual(a.labels, (14, 12, 1, 5, 5, 5, 5))
        self.assertEqual(a.emitted, ("0000",)*3 + ("0110",)*4)
        self.assertEqual(a.received, ("0000",)*5 + ("0010", "0110"))
        self.assertEqual(a.arriving, (14, 12, 1, 6, 6, 5, 5))
        self.assertEqual(a.remaining, "0110"*5)
        self.assertEqual(a.hits, (87714, 104836))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_every_delivery_lost(self):
        a = replay("1", 5, blank=range(5))
        self.assertEqual(a.emitted[-2:], ("0110", "0110"))
        self.assertEqual(a.received, ("0000",)*5)
        self.assertEqual(a.arriving[-2:], (6, 6))
        self.assertEqual(a.hits, ())

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_controls(self):
        for seed, labels in (("10", (11, 3, 11)), ("0", (8, 9, 9)), ("", (9, 9, 9))):
            a = replay(seed, 3, blank=[0, 2], nick=[1], right="010110")
            self.assertEqual(a.labels, labels)
            self.assertEqual(a.received, ("0000",)*3)
            self.assertEqual(a.arriving, labels)
            self.assertEqual(a.hits, ())


if __name__ == "__main__":
    unittest.main()
