from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.cyclic.scan_twin.cyclic_scan_twin import TAKE
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ARRIVE, packet
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.station.moving_reel_station import (ANCHOR, ID, PERIOD, PROMOTE, SEND, SETTLE,
                                 WORDS, literal, replay, step)
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import PACKETS


class MovingReelStation(TestCase):
    def test_transfers(self):
        for z, bits in enumerate(WORDS):
            self.assertEqual(step(bits), WORDS[(z+1) % 4])
            pins = int(literal(bits)[::-1], 2)
            seed = PROMOTE[2] | pins << 23
            for tail in range(64):
                self.assertEqual(_evolve(seed | tail << 26, 12) & 255, PACKETS[TAKE[z]])
            label = packet(ARRIVE[SEND[z]])
            seed = SETTLE[2] | int(label[::-1], 2) << 15
            for tail in range(4):
                self.assertEqual(_evolve(seed | tail << (15+len(label)), 12) & 7, pins)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_every_initial_triple(self):
        for n in range(8):
            bits = f"{n:03b}"
            trace = replay(bits, east="11000011", right="10101")
            answer = rule(*map(int, bits))
            self.assertEqual(trace.triples, (bits, step(bits)))
            self.assertEqual(trace.answers, str(answer))
            self.assertEqual(trace.alarms, () if answer else (ANCHOR,))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_feedback(self):
        trace = replay("000", (ID,)*5)
        self.assertEqual(trace.triples, WORDS+WORDS[:2])
        self.assertEqual(trace.answers, "01110")
        self.assertEqual(trace.alarms, (ANCHOR, 4*PERIOD+ANCHOR))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_selected_table(self):
        trace = replay("101", ("3333", "1111", ID, "0000"), right="100101")
        self.assertEqual(trace.triples, ("101", "010", "110", "001", "000"))
        self.assertEqual(trace.answers, "1111")
        self.assertEqual(trace.alarms, (PERIOD+ANCHOR,))
