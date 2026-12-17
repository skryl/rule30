from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta.difference.penta_difference import FINISH
from research.penta_toll.print.penta_toll_binary import batch, commands, gate_map, replay as binary
from research.penta_toll.print.penta_toll_print import (
    FINAL, KEYS, LAST, MASKS, ORDER, program, replay,
)
from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import MAPS as ASK, PACKETS
from research.two.five_maps.two_five_maps import CODES, MAPS


class TollPrintTests(TestCase):
    def test_masks(self):
        for m in range(16):
            key = KEYS[m]
            answers = set()
            for i, label in enumerate(ORDER[m]):
                v = _evolve((PACKETS[label] << 19)+CODES[key], 5)
                self.assertEqual(v >> 15 & 1, m >> i & 1)
                answers.add(MAPS[key][label])
            self.assertEqual(len(answers), 4)

    def test_binary(self):
        for x, y, f in product(range(2), range(2), range(16)):
            label = ASK[y][3-x]
            self.assertEqual(gate_map(f)[label], 3-(f >> (2*x+y) & 1))
        self.assertEqual(len(commands(batch(0, 1))), 779)

    def test_literal_positions(self):
        base = program(0, 0, MASKS, 6)
        altered = program(1, 1, MASKS, 6)
        self.assertEqual([(i, a ^ b) for i, (a, b) in enumerate(zip(base, altered))
                          if a != b], [(0, 1 << 18), (13, 1 << 18)])


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class TollOrbitTests(TestCase):
    def test_rearm(self):
        result = replay("001", "100", right="11001")
        self.assertEqual(result.wires, "101")
        self.assertEqual(result.alarms, (11235, 150309))
        self.assertTrue(result.sweeps[0].endswith(FINISH))
        self.assertTrue(result.sweeps[1].endswith(FINAL))
        self.assertTrue(result.sweeps[2].endswith(LAST))

    def test_three_edits(self):
        natural = replay("0", "1")
        for phase in ("x", "y", "wire"):
            altered = replay("0", "1", edit=(0, phase))
            self.assertEqual(altered.alarms, ())
            self.assertEqual(altered.sweeps == natural.sweeps, phase == "wire")
        self.assertEqual(natural.alarms, (11235,))

    def test_binary_carry(self):
        blocks = [((0, 6),)*59]*2
        self.assertEqual(binary(blocks).reports, "00")
        self.assertEqual(binary(blocks, edit=(0, 58)).reports, "11")

    def test_xor(self):
        blocks = [batch(0, 0), batch(0, 1)]
        for j in (0, 1):
            self.assertEqual(binary(blocks, edit=(0, j)).reports, "11")
