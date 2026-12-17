"""Free upper continuations, recurrent waits and real Queue launches."""
from random import Random
from unittest import TestCase

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_port.compass_queue_flare_port import advance, install, invariant, pin_row, replay, scan
from research.compass_queue.flare_switch.compass_queue_flare_switch import encode, tape
from research.general.orbits.orbits import sample


class TestQueueFlarePort(TestCase):
    def test_masks(self):
        phases = invariant()
        self.assertEqual(list(map(len, phases)),
                         [143, 117, 111, 123, 133, 135, 126, 125, 123, 120, 128, 139])
        self.assertEqual({x % 512 for x in phases[0]}, {120, 504})
        self.assertTrue(all(x in phases[0] or x % 512 == 376 for x in phases[-1]))
        for t, words in enumerate(phases):
            wall = sum(int(bit(47+i+39*t)) << i for i in range(5))
            self.assertEqual({x % 32 for x in words}, {wall})
        for x in phases[9]:
            outputs = advance(advance({x}, 9), 10)
            self.assertEqual({(y >> 7) % 4 == 2 for y in outputs}, {(x >> 9) % 4 == 0})
        words = {376}
        for t in range(11):
            words = advance(words, t, 9)
        self.assertEqual({x % 16 for x in words}, {0})

    def test_inner_veto(self):
        phases = invariant()
        exceptional = set()
        for x in phases[0]:
            words = {x}
            for t in range(11):
                words = advance(words, t)
            if any(v % 512 == 504 for v in words):
                exceptional.add(x)
                self.assertTrue(all(v % 512 == 504 for v in words))
        self.assertEqual(exceptional, {0x7078, 0xb078, 0xf078})
        self.assertTrue(exceptional.isdisjoint(phases[-1]))

    def test_first(self):
        for n in (0, 3, 9):
            for tail in ("0", "1", "1010101"):
                x = install("01000", n, tail)
                self.assertIsNone(scan(x, 8, n).first_pulse)
                self.assertEqual(scan(x, 9, n).first_pulse, 9)
                self.assertEqual(scan(x, 11, n).first_request, 11)
                self.assertIsNone(scan(x, 39+26*n, n).first_alarm)
                self.assertEqual(scan(x, 40+26*n, n).first_alarm, 40+26*n)

    def test_single_lows(self):
        for x, count in ((0x278, 34), (0x3e78, 49), (0x10678, 91)):
            y = scan(install(bin(x >> 9)[2:][::-1]), 1100)
            self.assertEqual(y.single_lows, count)
            self.assertEqual(y.first_pulse, 11*count+9)
            self.assertEqual(y.first_alarm, 11*count+40)

    def test_arbitrary(self):
        rng = Random(143)
        for n in range(10):
            x = install(f"{rng.getrandbits(200):0200b}", n, "00101")
            self.assertEqual(scan(x, 60, n).first_alarm,
                             scan(x, 60, n, backend="python").first_alarm)
            scan(x, 700, n)

    def test_nor(self):
        for pair in ("00", "01", "10", "11"):
            for n in (0, 3):
                for high in ("", "11011", "01110001110111"):
                    x = pin_row(pair, high, n, right="101")
                    _, seq = sample(x, [(0, -2, 4), (1, 9+13*n, 9)] +
                                    [(t, -2, 4) for t in range(1, 41+26*n)])
                    hit = next((i for i, v in enumerate(seq[:1]+seq[2:]) if v == "0011"), None)
                    self.assertEqual(hit, 30+26*n if pair == "00" else None)
                    self.assertEqual(seq[1], "00011110"+str(int(pair == "00")))

    def test_physical_replacement(self):
        for word in ("", "0", "1", tape(1, 0), tape(1, 1)):
            for j in (0, 5, 100):
                _, (prefix,) = sample(encode(word), [(11*j+10, 17-143, 143)])
                self.assertEqual(prefix[::-1], pin_row("00").left)

    def test_predictor(self):
        x = encode("1")
        times = [(t, -2, 4) for t in range(1922)]
        for i in (18, 19):
            _, seq = sample(x, times, flip=(1890, i))
            self.assertEqual(seq.index("0011"), 1921)

    def test_switch(self):
        for w in ("", "0", "1"):
            r = replay(w)
            self.assertGreater(r.blocked, 300)
            self.assertEqual(r.first_pulse, 1890 if w == "1" else None)
        for m in (0, 2, 6):
            t = 3*(m+1)
            for b in (0, 1):
                r = replay(tape(m, b))
                self.assertGreater(r.blocked, 2*m)
                self.assertEqual(r.first_pulse, 394+209*t if b else None)
                self.assertEqual(r.first_request, 396+209*t if b else None)
                self.assertEqual(r.first_alarm, 425+209*t if b else None)

    def test_bad(self):
        with self.assertRaises(ValueError):
            replay("0101")
        with self.assertRaises(ValueError):
            scan(install(), -1)
        with self.assertRaises(ValueError):
            scan(install(), 100, 1)
