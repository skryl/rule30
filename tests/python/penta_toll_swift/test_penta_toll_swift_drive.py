import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.penta_toll_swift.drive.penta_toll_swift_drive import (
    HANDOFF, LOOP, commands, install, packet, program, replay,
)


class DriveGateTests(unittest.TestCase):
    def test_empty_neighbor(self):
        for q, b in product(range(2), repeat=2):
            header = packet(q, b)
            result = sample(Row(header), [(1, 6, 1), (2, 5, 1)], "python")[1]
            self.assertEqual(result[1], header[7])
            if b:
                self.assertEqual(header[5:8], "10"+str(q))
                self.assertEqual(result[0], str(1-q))

    def test_constant_tail(self):
        self.assertEqual(commands(None, 3), LOOP*3)
        for word in ("", "1", "011", "1011"):
            chain = commands(word, 2)
            self.assertEqual(chain[:-5], program(word, 0)[:-1])
            self.assertEqual(chain[-5:], (HANDOFF,)+LOOP*2)

    def test_invalid(self):
        for action in (lambda: packet(0, 2), lambda: commands("x", 1),
                       lambda: commands(None, 0), lambda: replay(1, 0, 1, word="0"),
                       lambda: replay(1, 0, 1, flip=0), lambda: replay(1, 1, 1, flip=1)):
            with self.assertRaises(ValueError):
                action()


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class DriveOrbitTests(unittest.TestCase):
    def test_uniform_stock(self):
        rows = [install(q, b, 2) for q, b in product(range(2), repeat=2)]
        self.assertTrue(all(r.data[:-8] == rows[0].data[:-8] for r in rows))
        self.assertEqual(rows[1].data[:-1], rows[3].data[:-1])
        enabled = replay()
        self.assertEqual(enabled.alarms, (11235,))
        self.assertEqual(enabled.at_seven, "101")
        self.assertEqual(enabled.at_seven[1:], enabled.next_at_six)
        self.assertEqual(enabled.next_at_six, enabled.received_at_five)
        self.assertEqual(enabled.differing_rays[0], (139074, (2,)))
        self.assertEqual(replay(1, 0, 2, full=False).alarms, ())
        self.assertEqual(replay(0, 1, 2, full=False).alarms, (150309,))

    def test_generated_enable(self):
        positive = replay(word="1")
        self.assertEqual(positive.handoff, 417222)
        self.assertEqual(positive.generated, "01")
        self.assertEqual(positive.alarms, (428457,))
        changed = replay(word="1", flip=0, full=False)
        self.assertEqual(changed.generated, positive.generated)
        self.assertEqual(changed.at_seven, "110")
        self.assertEqual(changed.alarms, (567531,))
        disabled = replay(0, word="1", full=False)
        self.assertEqual(disabled.generated, "10")
        self.assertEqual(disabled.alarms, ())
