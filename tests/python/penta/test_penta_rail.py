import unittest
from itertools import product

from research.penta.print.penta_print import glyph, move
from research.penta.rail.penta_rail import display, frame, layout, replay, weave
from research.two_feedback.five.two_feedback_five import evaluate


class RailTests(unittest.TestCase):
    def test_all_slots(self):
        for payload, c, s in product(([], [3], [4, 0, 4]), "-01234", range(5)):
            code = layout(payload, frame(c))
            self.assertEqual(len(code), 139+41*len(payload))
            self.assertEqual(code,
                             glyph(c == "0", 0)+glyph(c == "1", 0)+
                             move(2 if c == "1" else 0)+glyph(c == "2", 0)+
                             move(1 if c == "3" else 0)+
                             "".join(glyph(c == "4", a) for a in payload))
            self.assertEqual(evaluate(map(int, code), s),
                             (s+{"1": 2, "3": 1}.get(c, 0)) % 5)

    def test_raw_rails(self):
        p = [2, 1]
        _, states, frames = replay(p, 3, list(map(frame, "01-234")))
        code = weave(p, frames)
        self.assertEqual(states, [3, 3, 0, 0, 0, 1, 1])
        want = "3----"+"-3---"+"-----"+"--0--"+"-----"+"---32"
        self.assertEqual(display(frames), want)
        self.assertEqual(code, weave(p, list(map(frame, want))))
        self.assertEqual(len(code), 6630)

    def test_reinstall(self):
        p = [2]
        _, phase, outputs = replay(p, 4, [frame("4")])
        _, next_phase, second = replay(p, phase[-1], outputs)
        self.assertEqual(display(outputs), "---1")
        self.assertEqual(next_phase, [4, 4, 4, 4, 1])
        self.assertEqual(display(second), "-"*13+"4--")

    def test_boundary(self):
        commands = [weave([], list(map(frame, c+"--"))) for c in "01"]
        self.assertEqual(commands[0][:8], commands[1][:8])
        self.assertEqual([w[8] for w in commands], ["0", "1"])
