import itertools
import unittest

from research.compass_bell_seven_sound.pilot.compass_bell_aperture_seven_sound_pilot import (
    Program, SHELL, gates, physical, plan, select,
)
from research.compass_queue.overview.compass_queue import launch
from research.watch_head_canal.overview.watch_head_canal import crossing


def words(size):
    for n in range(size+1):
        for bits in itertools.product("01", repeat=n):
            yield "".join(bits)


class PilotTests(unittest.TestCase):
    def test_plan_matches_independent_source(self):
        for rules in (("",), ("0",), ("01", "10", ""), ("1", "10"), ("10", "01", "011", "")):
            p = Program(rules)
            for w in words(4):
                index, terminal = 0, w
                for depth in range(5):
                    self.assertEqual(plan(p, w, depth),
                                     (index, launch(3*index, terminal)-launch(0, w)))
                    count = len(terminal)
                    terminal = list(p.states(terminal, count, index % len(rules)))[-1][1]
                    index += count

    def test_adversarial_continuation(self):
        for high, count, volume in ((False, 45, 350), (True, 56, 492)):
            rows = list(gates(high))
            self.assertEqual((len(rows), sum(len(v) for _, v in rows)), (count, volume))
            self.assertEqual(rows[0][0], 31+2*high)

    def test_real_write_then_empty(self):
        p = Program(("0",))
        x = physical(p, "1", 1)
        self.assertEqual((x.slot.period, x.slot.time, x.terminal, x.tip, x.loss),
                         (6, 198, "0", 0, None))
        y = physical(p, "1", 2)
        self.assertEqual((y.slot.period, y.slot.time, y.terminal, y.tip, y.loss),
                         (6, 342, "", 1, 45161))
        self.assertEqual(y.slot, select(p, "1", 13))

    def test_early_packet_contradiction(self):
        width, low, endings = list(crossing())[74]
        self.assertTrue(endings)
        self.assertGreaterEqual(width, 5)
        self.assertEqual((low % 32, SHELL % 32), (24, 8))

    def test_veto(self):
        self.assertIsNone(physical(Program(("0",)), "1", 2, veto=True).loss)

    def test_both_live_heads(self):
        for b in "01":
            r = physical(Program((b,)), "1", 1)
            self.assertEqual((r.terminal, r.tip, r.loss), (b, 0, None))

    def test_zero_commands_and_separation(self):
        for w in ("", "0", "1"):
            r = physical(Program(("",)), w, 0)
            self.assertEqual(r.loss, None if w else 701)
        self.assertEqual(physical(Program(("",)), "1", 1, extra=1).loss, 961+13*129)

    def test_raw_program(self):
        r = physical(Program(("0", "")), "01", 1)
        self.assertEqual((r.slot.time, r.slot.base+31, r.loss), (66, 2942, 9281))


if __name__ == "__main__":
    unittest.main()
