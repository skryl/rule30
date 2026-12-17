from pathlib import Path
from unittest import TestCase

from research.canal.ancestry_eight.canal_ancestry_chart import install
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.queue_veto.gate.queue_veto_gate import WORDS, table, witnesses


def replay(initial, flip=None, backend="auto"):
    _, frames = sample(initial, [(i, 0, 12) for i in range(46)], backend, flip=flip)
    first = next((i for i, frame in enumerate(frames) if frame[:2] == "01"), None)
    east = [int(f[1:][::-1], 2) for f in frames]
    return first, east


class QueueVetoGate(TestCase):
    def test_table(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "QueueVetoGateSet.lean"
        self.assertIn(table(), path.read_text())

    def test_cut(self):
        for seed, word in zip(witnesses(), WORDS):
            row = install(8, seed, 17)
            for backend in ("python", "auto"):
                t, east = replay(row, backend=backend)
                self.assertEqual((t, east[8] % 512), (16, word))
                self.assertTrue(east[8] & 16)
                edited, after = replay(row, (8, 5), backend)
                self.assertTrue(edited is None or edited >= 16)
                self.assertEqual(edited == 16, (word & 12) == 12)
                if word & 12 == 4:
                    self.assertEqual(edited, 42 if word == 0xb6 else 29)
                if not word & 4:
                    self.assertEqual(word, 0x7a)
                    self.assertIn(after[10], LOCKS[5])
                    self.assertIsNone(edited)

    def test_window(self):
        for tail in ("0", "1", "1100101"):
            self.assertEqual(replay(install(3, 0x7a, 9, tail=tail))[0], 8)
            quiet, after = replay(install(3, 0x6a, 9, tail=tail))
            self.assertIn(after[2], LOCKS[5])
            self.assertIsNone(quiet)
        self.assertNotEqual(replay(install(3, 0x17a, 9))[0], 8)
        self.assertEqual(replay(install(3, 0x716a, 15))[0], 34)
