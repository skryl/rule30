import unittest

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import signals
from research.general.rule30.rule30 import Program, words
from research.track.clock.track_clock import Listener, accepted, clock, detect
from research.track.signal.track_signal import table, trace


class Clock(unittest.TestCase):
    def test_three(self):
        for w, expected in [("00000", [170, 180, 190]), ("00100", [])]:
            pulses = list(clock("00100", w, 800))
            for dates in ([p.read for p in pulses], [p.launch for p in pulses]):
                self.assertEqual(list(detect(dates)), expected)
                self.assertEqual(list(detect(dates, aligned=True)), [190] if expected else [])
                self.assertEqual(list(detect(103 + 16*t for t in dates)), expected)
            self.assertEqual(not pulses[-1].head, w == "00000")

    def test_direct_rank(self):
        # An independent construction of each date from the whole tape.
        for p in words(3):
            if not p:
                continue
            period = Board(0, header(Program(table(p)))).P
            for w in words(3):
                pulses = list(clock(p, w, 240))
                reference = list(trace(p, w, 240))
                self.assertEqual(len(pulses), len(reference))
                initial = body(reference[0][1])+1
                for (k, tape), pulse in zip(reference, pulses):
                    rank = (body(tape)+1) << (3*k)
                    self.assertEqual(pulse.launch, period*(rank-initial))
                    self.assertEqual(pulse.read, pulse.launch+period*(3 << (3*k)))
                    if k == len(pulses)-1:
                        continue
                    duration = pulses[k+1].read-pulse.read
                    self.assertEqual(duration % 7, (pulses[k+1].launch-pulse.launch) % 7)
                    if not tape.startswith("1"):
                        self.assertFalse(accepted(duration))
                    elif k % 8 in (2, 4, 6):
                        self.assertTrue(accepted(duration))

                actual = set(detect(q.read for q in pulses))
                raw = set(signals(tape[:1] for k, tape in reference[:-1]))
                self.assertTrue(actual <= raw)
                narrow = set(detect((q.read for q in pulses), aligned=True))
                self.assertEqual(narrow, {t for t in raw if t % 8 == 6})

    def test_aligned_arbitrary(self):
        from random import Random

        rng = Random(705)
        for n in (0, 1, 20, 21, 22, 23, 24000):
            times = [11]
            for _ in range(n):
                times.append(times[-1]+rng.randrange(1, 1000))
            marks = list(detect(times))
            self.assertEqual(list(detect(times, aligned=True)),
                             [t for t in marks if t % 8 == 6])

    def test_finite_state(self):
        # No start signal or advance knowledge of the first pulse.
        device = Listener()
        device.wait(10**100)
        self.assertFalse(device.pulse())
        for k in range(22):
            bit = k in (0, 10, 20)
            for _ in range(7 if bit else 5):
                device.wait()
            self.assertEqual(device.pulse(), k == 20)
        self.assertTrue(device.alarm)

    def test_alias(self):
        # If P has length divisible by seven, phase 5 can hide a high.
        events = list(clock("1111111", "111", 160))
        times = [p.read for p in events]
        self.assertTrue(any(p.head == "1" and k % 8 == 5 and
                            not accepted(times[k+1]-times[k])
                            for k, p in enumerate(events[:-1])))
        with self.assertRaises(ValueError):
            list(detect([1, 2, 2]))
        with self.assertRaises(ValueError):
            list(detect([-1]))
