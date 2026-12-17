import random
import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.latch_adjacent.double_relay_bobbin_track_latch_adjacent import budget
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_tape.double_relay_bobbin_track_latch_tape import (
    Snapshot, TapeReader, advance, capture, establish, inspect, pair, single, unpack,
)
from research.track.origin.track_origin import dates
from research.track.signal.track_signal import encode


def tapes(payload, word, count):
    return [w for _, w in latch(payload).program.states(encode(word), count)]


def ready(strobe, earlier, later, distance):
    return (distance >= len(earlier)+2 or
            strobe and distance == len(earlier)+1 and later.startswith("0"))


class TapeTests(unittest.TestCase):
    def test_all_short_absolute_signals(self):
        for length in range(3, 10):
            for bits in product("01", repeat=length):
                raw = "".join(bits)
                for scale in (0, 1, 29, 360):
                    signal = (body(raw)+4) << scale
                    self.assertEqual(unpack(signal), raw)
                    self.assertEqual(single(signal+1), raw)

    def test_literal_single_date_and_future_bits(self):
        for word in ("00000", "00100", "1"):
            records = tapes("010", word, 720)
            heads = "".join(v[0] for v in records)
            for k, t in enumerate(dates("010", word, 500)):
                earlier = single(t)
                self.assertEqual(earlier, records[k])
                self.assertEqual(earlier, heads[k:k+len(earlier)])
                self.assertEqual(capture(t + (-1)**k*(1 << 282)), earlier)

    def test_pair_threshold_and_follow(self):
        for payload, word in (("010", "00000"), ("010", "00100"), ("", "1")):
            pulses = tuple(clock(payload, word, 450))
            records = tapes(payload, word, 450)
            for strobe in (False, True):
                time = [p.read if strobe else p.launch for p in pulses]
                for i in range(0, 310, 3):
                    earlier = records[i]
                    size = len(earlier)
                    for d in (1, 2, 3, size-1, size, size+1, size+2, size+9):
                        j = i+d
                        later = records[j]
                        expected = Snapshot(earlier, d, later)
                        gap = (time[j]-time[i]) << ((i+j) % 72)
                        self.assertEqual(advance(earlier, gap, strobe=strobe), expected)
                        result = inspect(gap, strobe=strobe)
                        self.assertEqual(result, expected if ready(strobe, earlier, later, d)
                                         else None)

    def test_two_independent_noisy_readings(self):
        rng = random.Random(8872)
        for word in ("00000", "00100"):
            records = tapes("010", word, 1350)
            times = tuple(dates("010", word, 1350))
            for i in (0, 9, 201, 209, 418):
                for shift in (0, 111):
                    a = rng.getrandbits(1260)
                    e = 1 << 282
                    for sign in (-1, 1):
                        x = a + (times[i] << shift) + sign*e
                        y = a + (times[i+1] << shift) - sign*e
                        self.assertIsNone(establish(x, y))
                        j = i+len(records[i])+2
                        y = a + (times[j] << shift) - sign*e
                        self.assertEqual(pair(x, y), Snapshot(records[i], j-i, records[j]))
                        anchor = establish(x, y)
                        self.assertLessEqual(abs(anchor-(a+(1 << shift))), e)
                        for k in (0, i, i+1, j, j+1, 1311):
                            t = a+(times[k] << shift)+rng.randint(-e, e)
                            self.assertEqual(capture(t, origin=anchor), records[k])
                        # A new exponent and a new input need only the same origin.
                        value = a+(1 << shift)+((body("111010")+4) << 321)-sign*e
                        self.assertEqual(capture(value, origin=anchor), "111010")

    def test_adaptive_restarts(self):
        rng = random.Random(631)
        panel = Board(0, header(latch("010").program)).P
        for word in ("00000", "00100"):
            records = tapes("010", word, 1700)
            pulses = tuple(clock("010", word, 1700))
            for strobe in (False, True):
                times = [p.read if strobe else p.launch for p in pulses]
                for step in (1, 5, 29):
                    keep = [i for i in range(300, 1701) if rng.randrange(step) == 0]
                    reader = TapeReader(strobe=strobe)
                    anchor = keep[0]
                    locked = False
                    resets = 0
                    for k, i in enumerate(keep):
                        e = budget(panel.bit_length()-1+137, keep, k, strobe=strobe)
                        value = (1 << 450)+((times[i]-times[keep[0]]) << 137)
                        result = reader.pulse(value+(-1)**k*e)
                        if locked or ready(strobe, records[anchor], records[i], i-anchor):
                            self.assertEqual(result, Snapshot(records[anchor], i-anchor, records[i]))
                            anchor = i
                            locked = True
                            if rng.randrange(7) == 0:
                                reader.restart()
                                resets += 1
                                locked = False
                        else:
                            self.assertIsNone(result)
                    self.assertGreater(resets, 0)


if __name__ == "__main__":
    unittest.main()
