"""Independent checks for the rechargeable strip and the two clocks."""
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_trio import PULSES
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_echo import (
    BEFORE, BEHIND, CHARGE, Echo, INSIDE, LATCH, OUTSIDE, RESET, WARM,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_motion import (
    CLOSE, LEFT_HISTORY, Motion, OPEN, PHASES, START, STRIPS, rotor,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def run(path, word):
    end, result = drive(tuple(map(int, path)), tuple(map(int, word)))
    return ''.join(map(str, end)), ''.join(map(str, result))


class MotionTest(unittest.TestCase):
    def test_reuse(self):
        for k in (0, 1, 2, 9):
            cold, hot = STRIPS[1]*k, STRIPS[0]*k
            self.assertEqual(run(CHARGE, cold), (CHARGE, hot))
            self.assertEqual(run(RESET, hot), (RESET, cold))
            for b in range(2):
                self.assertEqual(run(LATCH[b], cold), (LATCH[b], STRIPS[b]*k))

    def test_controller(self):
        for b, h in enumerate(START):
            x, y = LEFT_HISTORY[b], PULSES[1-b]
            self.assertEqual(run(h, STRIPS[b]), ('0'+x+h[-1], ''))
            self.assertEqual(run(x, OPEN), (y, ''))
            self.assertEqual(run(y, CLOSE), (h[2:], ''))

    def test_aged(self):
        for b in range(2):
            h = WARM+'00'+INSIDE[b]+'0'
            k = WARM+'0'+OUTSIDE[b]+'0'
            self.assertEqual(run(h, STRIPS[b]), (k, ''))
            self.assertEqual(run(PULSES[1-b], BEFORE), (INSIDE[b], ''))
            self.assertEqual(run(OUTSIDE[b][:7], BEHIND), (PULSES[1-b], ''))

    def test_generate(self):
        self.assertEqual(run('444', '2'), ('444', '12'))
        self.assertEqual(run('444', '1'), ('444', '1'))
        for n in (0, 1, 13):
            for j, p in enumerate(PHASES):
                a = '1202'[j]*n+rotor(j)
                i = (j+1) % 4
                b = '1202'[i]*n+rotor(i)
                self.assertEqual(run(str(p), a), (str(PHASES[i]), b))

    def test_echo_size(self):
        for x, bits in ((31, 167205476199725), (33, 167205476199795)):
            raw, root = Echo().setup_echo(x)
            self.assertEqual(raw.length[root], bits)

    def test_motion_size(self):
        for x, bits in ((3, 270172399425), (8, 270172399600)):
            raw, root = Motion().setup_motion(x, 13)
            self.assertEqual(raw.length[root], bits)


if __name__ == '__main__':
    unittest.main()
