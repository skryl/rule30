from pathlib import Path
from unittest import TestCase

from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS, NORMAL
from research.queue_veto.hops.queue_veto_hops import HIGH, LOW, OTHER, high_table, low_table
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET

BROKEN = 0x7c16c9614be5927af46e5e17e22f16
WALL = "".join(str(v >> 11 & 1) for v in COLUMNS)


def readings(seed, width, tail="0", edit=False, backend="auto"):
    row = Row(f"{seed:0{width}b}"[::-1][:width], 1, WALL, tail)
    _, rows = sample(row, [(t, 0, 99) for t in range(431)], backend,
                     flip=(106, 89) if edit else None)
    if edit:
        r = rows[106]
        assert r[89] == "0"
        rows[106] = r[:89]+"1"+r[90:]
    recovered = rows[53][:42] == WALL[:42][::-1], rows[106][:83] == WALL[:83][::-1]
    first = next((t for t, r in enumerate(rows) if r[:2] == "01"), None)
    tip = "".join(r[0] for r in rows)
    alarm = next((t for t in range(4, len(tip)) if tip[t-4:t+1] not in NORMAL), None)
    locked = int(rows[106][83:94][::-1], 2) in LOCKS[11] and recovered[1]
    packet = int(rows[171][83:99][::-1], 2)
    return recovered, first, alarm, locked, packet


class QueueVetoHops(TestCase):
    def test_table_generation(self):
        root = Path(__file__).resolve().parents[3] / "Rule30"
        self.assertIn(high_table(), (root / "QueueVetoBandTable.lean").read_text())
        self.assertIn(low_table(), (root / "QueueVetoCalmTable.lean").read_text())

    def test_controls(self):
        self.assertEqual(LOW ^ HIGH, 1 << 101)
        for tail in ("0", "1", "0011101"):
            self.assertEqual(readings(HIGH, 151, tail), ((True, True), 429, 430, False, PACKET))
            quiet = ((True, True), None, None, True)
            self.assertEqual(readings(LOW, 117, tail)[:4], quiet)
            self.assertEqual(readings(HIGH, 151, tail, edit=True)[:4], quiet)

    def test_tightness(self):
        self.assertEqual((HIGH ^ OTHER) % (1 << 150), 0)
        self.assertEqual((LOW ^ BROKEN) % (1 << 116), 0)
        for backend in ("python", "auto"):
            self.assertEqual(readings(OTHER, OTHER.bit_length(), backend=backend)[1], None)
            self.assertFalse(readings(BROKEN, BROKEN.bit_length(), backend=backend)[0][1])
