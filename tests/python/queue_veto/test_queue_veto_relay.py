from pathlib import Path
from unittest import TestCase

from research.general.orbits.orbits import sample
from research.queue_veto.relay.queue_veto_relay import BASE, LATE, PAYLOAD, table
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET

ALTERNATE = 0x41eb5e9faf8a94b3e9b253d17ce74a


def run(word, width=115, tail="0", edit=False, backend="auto"):
    wall = "".join(str(z >> 3 & 1) for z in COLUMNS)
    x = Row(f"{word:0{width}b}"[::-1][:width], 1, wall, tail)
    _, rows = sample(x, [(t, 0, 74) for t in range(302)], backend,
                     flip=(53, 72) if edit else None)
    arrival = next((t for t, r in enumerate(rows) if r[:2] == "01"), None)
    packet = int(rows[165][42:58][::-1], 2)
    return arrival, packet


class QueueVetoRelay(TestCase):
    def test_tables(self):
        folder = Path(__file__).resolve().parents[3] / "Rule30"
        for module, name, args in (
                ("Relay", "transit", (LATE, 115, 53, True)),
                ("Relay", "echo", (PAYLOAD, 56, 112)),
                ("Control", "front", (BASE ^ (1 << 27), 48, 112)),
                ("Control", "stop", (PAYLOAD ^ (1 << 30), 56, 108)),
                ("Idle", "idle", (BASE, 106, 187, True))):
            data = (folder / f"QueueVeto{module}Table.lean").read_text()
            self.assertIn(table(name, args), data)

    def test_independent_tails(self):
        for tail in ("0", "1", "001011"):
            for z in (BASE, LATE):
                self.assertEqual(run(z ^ (1 << 27), 48, tail)[0], 112)
            self.assertEqual(run(LATE, tail=tail), (294, PACKET))
            self.assertIsNone(run(BASE, 106, tail)[0])
            self.assertIsNone(run(LATE, tail=tail, edit=True)[0])

    def test_sharp(self):
        self.assertEqual((LATE ^ ALTERNATE) % (1 << 114), 0)
        self.assertEqual((LATE ^ ALTERNATE) >> 114 & 1, 1)
        for backend in ("python", "auto"):
            self.assertEqual(run(ALTERNATE, ALTERNATE.bit_length(), backend=backend),
                             (None, 0xdedb))
