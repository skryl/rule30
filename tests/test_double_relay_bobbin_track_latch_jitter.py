import random
import unittest

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.latch_strobe.double_relay_bobbin_track_latch_guard import compare, reports as exact_strobes
from research.double_relay_bobbin_track.latch_jitter.double_relay_bobbin_track_latch_jitter import (
    Receiver, budget, measure, pack, reference, reports,
)
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import decode, reports as exact_launches
from research.track.origin.track_origin import dates
from research.track.signal.track_signal import encode


def rank(payload):
    panel = Board(0, header(latch(payload).program)).P
    return panel.bit_length()-1


class JitterTests(unittest.TestCase):
    def compare_replay(self, nominal, keep, exponent, strobe, rng):
        exact = exact_strobes if strobe else exact_launches
        expected = tuple(exact(nominal))
        radii = [budget(exponent, keep, i, strobe=strobe) for i in range(len(keep))]
        for pattern in (1, -1, 0):
            anchor = 0
            receiver = Receiver(strobe=strobe)
            observed = []
            for i, (t, limit) in enumerate(zip(nominal, radii)):
                error = pattern*(-1)**i*limit if pattern else rng.randint(-limit, limit)
                date = t+error
                if i:
                    gap = t-nominal[anchor]
                    self.assertEqual(measure(receiver.state, date), gap)
                    replace = compare(gap)[1] if strobe else decode(gap) is not None
                    if replace:
                        anchor = i
                if receiver.pulse(date):
                    observed.append(i)
            self.assertEqual(tuple(observed), expected)
        return expected

    def test_minimum_panel_and_extreme_errors(self):
        self.assertEqual(rank(""), 284)
        rng = random.Random(54411)
        for strobe in (False, True):
            base = [p.read if strobe else p.launch for p in clock("", "0", 230)]
            for start in (0, 1, 15, 36, 38):
                keep = range(start, len(base))
                for e in (0, 41):
                    ideal = [(1 << 283)+9+((base[j]-base[start]) << e) for j in keep]
                    self.assertTrue(self.compare_replay(ideal, keep, 284+e, strobe, rng))

    def test_independent_errors_and_thinning(self):
        rng = random.Random(1173)
        for word in ("00000", "00100"):
            base = tuple(clock("010", word, 1600))
            for strobe in (False, True):
                trace = [p.read if strobe else p.launch for p in base]
                for period in (1, 2, 5, 19, 27, 41):
                    keep = [i for i in range(len(trace)) if rng.randrange(period) == 0]
                    e = rng.randrange(380)
                    origin = rng.getrandbits(777)+(1 << 283)
                    ideal = [origin+((trace[j]-trace[keep[0]]) << e) for j in keep]
                    fired = self.compare_replay(ideal, keep, rank("010")+e, strobe, rng)
                    self.assertEqual(bool(fired), word == "00000")

    def test_literal_dates(self):
        keep = (0, 1, 9, 16, 58, 201, 205, 220, 221, 222, 256, 513, 2049)
        rng = random.Random(691)
        for word, expected in (("00000", (8, 10, 11, 12)), ("00100", ())):
            raw = encode(word)
            scale = len(raw)+1
            exponent = rank("010")+scale
            offset = ((1+body(raw)) << exponent)+1
            literal = dates("010", word, keep[-1])
            nominal = [t for j, t in enumerate(literal) if j in keep]
            independent = clock("010", word, keep[-1])
            self.assertEqual(nominal, [offset+(p.read << scale)
                                       for j, p in enumerate(independent) if j in keep])
            self.assertEqual(self.compare_replay(nominal, keep, exponent, True, rng), expected)
            noisy = [t+(-1)**i*budget(exponent, keep, i, strobe=True)
                     for i, t in enumerate(nominal)]
            self.assertEqual(tuple(reports(noisy, strobe=True)), expected)

    def test_pack_and_invalid_samples(self):
        t = (1 << 845)+(1 << 515)+849
        for d in (0, 1, 19, 281, 282, 666, 1024):
            s = pack(d, t)
            self.assertEqual(s & -s, 1 << d)
            self.assertEqual(reference(s), (t >> d) << d)
            self.assertEqual(pack(d+19, reference(s)), pack(d+19, t))
        with self.assertRaises(ValueError):
            measure(0, t)
        r = Receiver()
        with self.assertRaises(ValueError):
            r.pulse(-1)
        self.assertFalse(r.pulse(t))
        with self.assertRaises(ValueError):
            r.pulse(t)


if __name__ == "__main__":
    unittest.main()
