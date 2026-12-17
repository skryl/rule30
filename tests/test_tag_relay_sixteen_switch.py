import os
import random
import unittest

from research.tag_relay_apex.bridge import tag_relay_sixteen_switch as s


class SwitchTests(unittest.TestCase):
    def test_raw_commands(self):
        for phase in s.PHASES:
            for name in s.SHIFTS:
                _, _, _, out = s.replay((name,), phase, "1010111", right="011")
                self.assertEqual(out, s.SHIFTS[name][phase])

    def test_cards(self):
        for mode in (True, False):
            for a in s.PHASES:
                for b in s.PHASES:
                    script = s.slot(mode, a, b)
                    self.assertEqual(sum(t for _, _, t in s.steps(script)), s.SLOT_TICKS)
                    self.assertEqual(sum(t-w for _, w, t in s.steps(script)), s.SLOT_SITE)
                    for i in s.PHASES:
                        goal = b if i == a else a if i == b and not mode else i
                        self.assertEqual(s.act(script, i), goal)

    def test_tables(self):
        rng = random.Random(307)
        for rank in range(1, 17):
            image = rng.sample(s.PHASES, rank)
            table = image + rng.choices(image, k=16-rank)
            rng.shuffle(table)
            code = s.compile(table)
            self.assertEqual(len(code), 16)
            for i in s.PHASES:
                self.assertEqual(s.act("".join(code), i), table[i])

    def test_slot_continuation(self):
        for mode, a, b in ((False, 1, 10), (True, 7, 3)):
            _, t, x, result = s.replay((s.slot(mode, a, b),), a, "1011001"*6, right="0011")
            self.assertEqual((t, x, result), (6329, -2640, b))

    @unittest.skipUnless(os.environ.get("APEX_BRIDGE_FULL"), "large moving cone")
    def test_full_table(self):
        table = tuple((i*i+3*i+7) % 16 for i in s.PHASES)
        _, t, x, out = s.replay(s.compile(table), 9, "01110"*19, right="11010")
        self.assertEqual((t, x, out), (101264, -42240, table[9]))


if __name__ == "__main__":
    unittest.main()
