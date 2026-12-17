import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.turn.hidden_tile_turn import COMMANDS, TONE, initial_site, install, packet, replay
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class TurnTest(unittest.TestCase):
    def test_right_continuation(self):
        for c, (k, f) in COMMANDS.items():
            for b in (0, 1):
                for tail in ("0", "1", "00011101"):
                    with self.subTest(gate=c, value=b, suffix=tail):
                        row = Row(packet(c) + str(b), -137, "0", tail)
                        probes = [(t, -137 + t, 2) for t in range(78)] + [(78, -59, 1)]
                        values = sample(row, probes, "python")[1]
                        self.assertEqual("".join(str(int(q[::-1], 2)) for q in values[:-1]), TONE)
                        self.assertEqual(int(values[-1]), (k & b) ^ f)

    def test_switches(self):
        def changes(a, b):
            return [i - 137 for i, (x, y) in enumerate(zip(packet(a), packet(b))) if x != y]

        self.assertEqual(changes("0", "I"), [-2, -1])
        self.assertEqual(changes("I", "N"), [-16, -15, -14, -12, -11, -9, -7, -5, -4])
        self.assertEqual(changes("0", "1"), changes("I", "N"))
        self.assertEqual(changes("1", "N"), changes("0", "I"))

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build both accelerators")
    def test_program(self):
        a = install("NN0N", 0)
        b = install("NN0N", 1)
        self.assertEqual([a.start + i for i, (x, y) in enumerate(zip(a.data, b.data)) if x != y],
                         [initial_site(4)])
        q = replay("NN0N", 1, toggle=3)[1]
        self.assertEqual((q.states, q.reports, q.changed), ("10101", (29224,), ()))
        q = replay("NN0N", 1, toggle=1)[1]
        self.assertEqual(q.reports, q.changed)
        q = replay("NIN", 0, toggle=1)[1]
        self.assertEqual((q.states, q.reports, q.changed), ("0110", (), (23298,)))
        self.assertEqual(replay("", 1, toggle=0)[1].reports, (5520,))
