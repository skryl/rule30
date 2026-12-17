from pathlib import Path
import unittest

from research.canal.wedge.canal_wedge import BASE, IDLE, certificate, gate, replay, stages


class WedgeTests(unittest.TestCase):
    def test_direction(self):
        self.assertEqual(gate(IDLE), BASE | (8 << 32))
        self.assertEqual(gate("0110"), BASE | (6 << 32))
        with self.assertRaises(ValueError):
            gate("011")

    def test_certificate(self):
        source = Path(__file__).resolve().parents[1]/"Rule30"/"CanalWedgeTable.lean"
        self.assertIn(certificate(), source.read_text())
        self.assertEqual(len(list(stages(True))), 56)
        self.assertEqual(len(list(stages(False))), 86)

    def test_all_contacts(self):
        for k in range(16):
            word = f"{k:04b}"
            for links, tail in ((0, ""), (1, "1"), (3, "101101001101")):
                _, hit, miss = replay(word, links, tail)
                due = 85+129*links
                self.assertEqual((hit, miss), (None, None) if word == IDLE else (due, due+1))

    def test_reference(self):
        for word in ("0110", "0000", "1111", IDLE):
            self.assertEqual(replay(word)[1:], replay(word, backend="python")[1:])
