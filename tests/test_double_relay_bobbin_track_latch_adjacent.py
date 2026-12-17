import random
import unittest

from research.compass_queue.overview.compass_queue import header
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.latch_adjacent.double_relay_bobbin_track_latch_adjacent import (
    Listener, append, budget, high, nibble, odd, reports, valuation,
)
from research.double_relay_bobbin_track.latch_strobe.double_relay_bobbin_track_latch_guard import compare, reports as exact_strobes
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import decode, reports as exact_launches
from research.track.origin.track_origin import dates
from research.track.signal.track_signal import encode


def rank(payload):
    return Board(0, header(latch(payload).program)).P.bit_length()-1


class AdjacentTests(unittest.TestCase):
    def check_stream(self, nominal, pulses, keep, exponent, strobe, rng):
        expected = tuple((exact_strobes if strobe else exact_launches)(nominal))
        for sign in (1, -1, 0):
            anchor = 0
            observed = []
            receiver = Listener(strobe=strobe)
            for i, t in enumerate(nominal):
                bound = budget(exponent, keep, i, strobe=strobe)
                error = sign*(-1)**i*bound if sign else rng.randint(-bound, bound)
                event = receiver.pulse(t+error)
                if not i:
                    self.assertIsNone(event)
                    continue
                self.assertEqual(event.duration, t-nominal[i-1])
                self.assertEqual(valuation(receiver.register),
                                 exponent+3*keep[i-1]+strobe)
                if i >= 2:
                    self.assertEqual(event.previous_spacing, keep[i-1]-keep[i-2])
                else:
                    self.assertIsNone(event.previous_spacing)
                if strobe:
                    self.assertEqual(event.head, pulses[keep[i-1]].head == "1")
                    self.assertEqual(event.consecutive, keep[i] == keep[i-1]+1)
                interval = t-nominal[anchor]
                refresh = compare(interval)[1] if strobe else decode(interval) is not None
                self.assertLess(receiver.memory, 1 << 69)
                if refresh:
                    self.assertEqual(receiver.memory, 0)
                    anchor = i
                else:
                    full = interval >> valuation(interval)
                    self.assertEqual(odd(receiver.memory), full % (1 << 63))
                if event.reported:
                    observed.append(i)
            self.assertEqual(tuple(observed), expected)
        return expected

    def test_literal_extremes(self):
        keep = (0, 1, 9, 16, 58, 201, 205, 220, 221, 222, 256, 513, 2049)
        rng = random.Random(975)
        for word, expected in (("00000", (8, 10, 11, 12)), ("00100", ())):
            raw = dates("010", word, keep[-1])
            pulses = tuple(clock("010", word, keep[-1]))
            nominal = [t for j, t in enumerate(raw) if j in keep]
            exponent = rank("010")+len(encode(word))+1
            self.assertEqual(self.check_stream(nominal, pulses, keep, exponent, True, rng),
                             expected)
            noisy = (t+(-1)**i*budget(exponent, keep, i) for i, t in enumerate(nominal))
            self.assertEqual(tuple(reports(noisy)), expected)

    def test_arbitrary_origins_and_losses(self):
        rng = random.Random(1886)
        for payload, word in (("", "0"), ("010", "00000"), ("010", "00100")):
            pulses = tuple(clock(payload, word, 1400))
            for strobe in (False, True):
                base = [p.read if strobe else p.launch for p in pulses]
                for period in (1, 2, 5, 16, 37):
                    keep = [i for i in range(len(base)) if rng.randrange(period) == 0]
                    e = 0 if not payload else rng.randrange(330)
                    origin = (1 << 283)+rng.getrandbits(389)
                    nominal = [origin+((base[i]-base[keep[0]]) << e) for i in keep]
                    fired = self.check_stream(nominal, pulses, keep, rank(payload)+e,
                                              strobe, rng)
                    self.assertEqual(bool(fired), word != "00100")

    def test_head_and_loss_on_every_short_pair(self):
        for word in ("00000", "00100", "0"):
            pulses = tuple(clock("010", word, 330))
            for i, p in enumerate(pulses[:300]):
                for d in range(1, 31):
                    tag = nibble((pulses[i+d].read-p.read) << (i+d))
                    self.assertEqual(high(tag), p.head == "1")
                    self.assertEqual(tag < 2, d == 1)

    def test_saturated_carry(self):
        rng = random.Random(1337)
        for first in range(3):
            old, memory, total = 279, 0, 0
            for i, step in enumerate((3, 3, 60, 3, 300, 999)):
                new = old+step
                extra = first if i == 0 else rng.randrange(3)
                duration = (rng.getrandbits(254) | 1) << (new+extra)
                total += duration
                memory = append(memory, old, new, duration)
                self.assertLess(memory, 1 << 69)
                self.assertEqual(odd(memory), (total >> valuation(total)) % (1 << 63))
                old = new
            self.assertEqual((memory-1) % 66, 65)

    def test_bad_dates(self):
        listener = Listener()
        with self.assertRaises(ValueError):
            listener.pulse(-1)
        self.assertIsNone(listener.pulse(0))
        with self.assertRaises(ValueError):
            listener.pulse(1)


if __name__ == "__main__":
    unittest.main()
