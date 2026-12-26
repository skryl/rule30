"""Independent checks for the growth, cursor mismatch and closed readout."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_trio import PULSES
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_dispatch import (
    EAST, FINISH, INSIDE, WEST,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_feedback import (
    AIM, COLD, Feedback, HOT, PATH, READOUT, RESTORE,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_schedule import (
    HISTORIES, QUIET, TABLE,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def run(path, word):
    out, labels = drive(tuple(map(int, path)), tuple(map(int, word)))
    return ''.join(map(str, out)), ''.join(map(str, labels))


def mark(b):
    return WEST[b]+(COLD if b else HOT)+EAST[b]


class FeedbackTest(unittest.TestCase):
    def test_growth(self):
        self.assertEqual((len(COLD), len(HOT)), (17, 57))
        for b, path in enumerate(HISTORIES):
            inside = path+INSIDE[b]
            self.assertEqual(run(inside, COLD), (inside, COLD if b else HOT))
            full = path+FINISH[b]
            self.assertEqual(run(full, mark(1)), (full, mark(b)))
        for choices in product(HISTORIES, repeat=3):
            path = ''.join(s+QUIET for s in choices)
            self.assertEqual(run(path, mark(1)), (path, mark(1)))

    def test_feedback(self):
        for b, path in enumerate(PATH):
            self.assertEqual(run(path, mark(b)), ('0'+READOUT[b]+AIM[b], ''))
            self.assertEqual(run(READOUT[b], '0'), (PULSES[1+b], ''))
            self.assertEqual(run(PULSES[1+b], RESTORE), (path[2:9], ''))
        self.assertEqual(PATH[0][:2], PATH[1][:2])
        self.assertNotEqual(PATH[0][2], PATH[1][2])
        # Empty interiors would give exactly the same next row.
        for phase in '01234':
            self.assertEqual(run(phase, WEST[0]+EAST[0]), run(phase, WEST[1]+EAST[1]))

    def test_size(self):
        machine = Feedback()
        for n, expected in [(8, 243372875815), (3, 243372875640)]:
            raw, root = machine.setup_event(n, (TABLE, TABLE), '213', '0011')
            self.assertEqual(raw.length[root], expected)


if __name__ == '__main__':
    unittest.main()
