"""Independent source and physical checks for the stationary queue."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.port.double_relay_port import (ACTION, PACKET, PERIOD, SOURCE, STATES, WORDS, install,
                               intervention, launch, program, replay)
from research.general.orbits.orbits import EXE


class Local(unittest.TestCase):
    def test_closed(self):
        for phase, domain in enumerate(STATES):
            for q in domain:
                with self.subTest(phase=phase, word=WORDS[q]):
                    _, out = list(SOURCE.states(WORDS[q], 1, phase))[-1]
                    after = ACTION[phase][q]
                    self.assertEqual(WORDS[after], out)
                    self.assertIn(after, STATES[(phase+1) % 3])
        self.assertEqual(PACKET[1] ^ PACKET[2], 128)
        self.assertEqual(intervention(4), (20361, -301))
        self.assertEqual(intervention(6), (33493, -301))

    def test_fixed(self):
        for phase in range(3):
            steps = program(6, phase)
            self.assertEqual(steps[:3]*2, steps)
            self.assertEqual(steps[1:], program(5, (phase+1) % 3))
            self.assertTrue(all(step.period == PERIOD for step in steps))

    def test_reject(self):
        for state, phase in ((-1, 0), (3, 0), (4, 2), (2, 3)):
            with self.assertRaises(ValueError):
                install(2, state, phase)
        for count, bit in ((0, 1), (1, -1), (1, 2)):
            with self.assertRaises(ValueError):
                launch(count, bit)
        with self.assertRaises(ValueError):
            intervention(0)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_cycle(self):
        normal = replay(11)
        self.assertEqual(normal.station, (1, 4, 3, 2, 1, 2)*2)
        self.assertEqual(normal.words[:4], ("11", "101", "01", "1"))
        self.assertEqual(normal.hits("1"), (20816, 33948, 60212))
        self.assertEqual(normal.hits("11"), (1118, 40514))
        self.assertEqual(normal.hits(""), ())
        self.assertEqual(normal.written[:6], (78, 238, 178, 50, 178, 50))

        delay = replay(11, edit=6)
        self.assertEqual(normal.events[:5], delay.events[:5])
        self.assertEqual(normal.written[:6], delay.written[:6])
        self.assertEqual((normal.pin[5], delay.pin[5]), (0, 1))
        self.assertEqual(delay.hits("11"), (1118, 60212))
        self.assertEqual(delay.hits(""), ())

        stopped = replay(11, edit=4)
        self.assertEqual(normal.events[:3], stopped.events[:3])
        self.assertEqual(normal.written[:4], stopped.written[:4])
        self.assertEqual((normal.pin[3], stopped.pin[3]), (0, 1))
        self.assertEqual(stopped.hits(""), tuple(33948+PERIOD*n for n in range(6)))
        self.assertEqual(stopped.station[4:7], (2, 1, 0))

    def test_launch(self):
        for phase in range(2):
            x, y = (launch(5, b, phase).row for b in range(2))
            self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
            self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data, strict=True))
                              if a != b], [-2])
            short, long = (replay(5, phase=phase, bit=b) for b in range(2))
            self.assertEqual((short.written[0], long.written[0]), (50, 178))
            self.assertEqual((short.pin[0], long.pin[0]), (0, 1))
            self.assertEqual(short.hits(""), ())
            if phase == 0:
                self.assertEqual(long.hits(""), ())
                self.assertEqual((short.hits("11"), long.hits("11")), ((7684,), (27382,)))
            else:
                self.assertEqual(long.hits(""), (14250, 20816, 27382))
            alternate = replay(5, phase=phase, bit=0, edit=1)
            self.assertEqual(alternate.events, long.events)
            self.assertEqual(alternate.station[1:], long.station[1:])

    def test_boundary(self):
        self.assertEqual(replay(0).station, (1,))
        self.assertEqual(replay(2, state=0).words, ("", ""))
        for i in (0, 1, 3):
            with self.assertRaises(ValueError):
                replay(2, edit=i)


if __name__ == "__main__":
    unittest.main()
