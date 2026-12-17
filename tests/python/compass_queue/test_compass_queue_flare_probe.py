"""The one-cell probe into a three-state switch."""
from unittest import TestCase

from research.compass_queue.flare_growth_switch.compass_queue_flare_growth_switch import commands, detected
from research.compass_queue.flare_probe.compass_queue_flare_probe import contact, replay, row
from research.general.rule30.rule30 import words


class TestProbe(TestCase):
    def test_pair(self):
        for ops in ("sss", "ssss"):
            d = 15+5434*len(ops)
            x, y = [row(ops, bit, "1011010010", through=d+60) for bit in (0, 1)]
            self.assertEqual(x.start, y.start)
            self.assertEqual(x.left, y.left)
            diff = [x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b]
            self.assertEqual(diff, [contact(ops)])

    def test_replay(self):
        self.assertEqual(replay("ssss", 1, "1111111111111")[2], 21767)
        self.assertIsNone(replay("ssss", 0, "1111111111111")[2])
        self.assertEqual(replay("sss", 0, "01000110101101")[2], 16333)
        self.assertIsNone(replay("sss", 1, "01000110101101")[2])

    def test_terminal(self):
        for u in words(10):
            cmds = commands(u+"0")
            for b in "01":
                state = 0 if b == "1" and len(u) % 4 != 2 else 2
                for f in cmds:
                    state = f[state]
                self.assertEqual(state == 0, detected(u+b), (u, b))

    def test_bad(self):
        for ops, b in (("sss", 2), ("cc", 1), ("smx", 0)):
            with self.assertRaises(ValueError):
                row(ops, b)
