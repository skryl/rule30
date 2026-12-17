from pathlib import Path
from unittest import TestCase

from research.canal.ancestry_eight.canal_ancestry_chart import install
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.queue_veto.isolation.queue_veto_isolation import table


def read(seed, wait, backend):
    phase = (3-wait) % 13
    _, rows = sample(install(phase, seed, seed.bit_length()),
                     [(t, 0, 15) for t in range(55)], backend)
    t = next((i for i, r in enumerate(rows) if r[:2] == "01"), None)
    lock = next((i for i, r in enumerate(rows)
                 if int(r[1:12][::-1], 2) in LOCKS[(phase+i) % 13]), None)
    return int(rows[wait][1:][::-1], 2), t, lock


class QueueVetoIsolation(TestCase):
    def test_table(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "QueueVetoIsolationTable.lean"
        self.assertIn(table(), path.read_text())

    def test_limits(self):
        pairs = [(13, 19, 19, 0x17526e4, 0x1201b084, None, 42),
                 (14, 18, 18, 0x60de, 0x64ccc92, 39, None),
                 (14, 19, 2, 0x70b9fcc, 0x1a, None, 3),
                 (14, 19, 5, 0x817b84, 0xb4b2, 13, None)]
        for width, t, s, a, b, other_time, lock in pairs:
            for backend in ("python", "auto"):
                x, hit, _ = read(a, t, backend)
                y, other, locked = read(b, s, backend)
                self.assertEqual((x ^ y) % (1 << width), 16)
                self.assertTrue(x & 16)
                self.assertEqual(hit, t+8)
                self.assertEqual(other, other_time)
                if lock is not None:
                    self.assertLessEqual(locked, lock)
