"""Exact arithmetic checks for every possible tap residue."""

from unittest import TestCase

from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import detect
from research.double_relay_bobbin_track.latch_duo_east.double_relay_bobbin_track_latch_duo_east import Preview, example, windows
from research.general.rule30.rule30 import Row


class East(TestCase):
    def test_strobes(self):
        for payload in ("001", "1111000000"):
            word = "101"
            for c in windows(payload, word, 64):
                self.assertEqual(c.unit, 1 << (384*len(payload)+476+24*len(word)+1+3*c.index))
                for k in (0, 1, 143, 1 << 201):
                    self.assertEqual(c.date(k) % 7, c.tick % 7)
                    self.assertEqual(c.date(k) % (1 << 20), 1)
                    self.assertEqual(c.date(k)-c.tick, 28*k*c.unit)
                    self.assertGreater(c.bounds(k)[0], 0)

    def test_every_phase(self):
        c = list(windows("001", "10", 18, lambda i: i+1))[-1]
        for distance in range(80, 80+143):
            for flare in (True, False):
                used = set()
                for x in range(143):
                    k = c.select(7, x, distance, flare=flare)
                    used.add(k)
                    t = c.date(k)
                    site = c.site(k, distance)
                    self.assertEqual((38+site+39*t if flare else site) % 143, x)
                self.assertEqual(used, set(range(c.start(7), c.start(7)+143)))

    def test_independent_counts(self):
        last, prior = 0, 0
        for c in windows("001", "1", 129, lambda i: (1 << i) if i%3 else i%2):
            if not c.copies:
                continue
            first = c.start(0)
            end = c.start(c.copies-1)+142
            self.assertGreater(c.bounds(first)[0], last)
            self.assertLess(prior, 2*first)
            self.assertGreaterEqual(c.bounds(first)[0], c.tick+24*c.unit+1)
            last, prior = c.date(end), end

    def test_variable_retries(self):
        expected = [634, 826, 1042, 1130, 1218, 1306, 1394, 1482, 1570]
        for word, result in (("0"*11, expected), ("0"*10+"1", [])):
            self.assertEqual(example("001", word, 1600, 124, 0), result)
            dates = []
            for c in windows("001", word, 1600, lambda i: 1+i%11):
                if c.head == "0":
                    continue
                for j in range(c.copies):
                    if j == c.copies-1 or (j+c.index) % 5 == 0:
                        k = c.select(j, c.index*j, 11*c.index+5)
                        dates.append((c.index, c.date(k)))
            hits = [dates[i][0] for i in detect((t for _, t in dates), literal=True)]
            self.assertEqual(hits, result)

    def test_preview_phase(self):
        c = list(windows("001", "10", 18, lambda i: 4))[-1]
        for near in (True, False):
            for far in (True, False):
                v = Preview(c, near, far)
                for distance in range(143):
                    for goal in range(143):
                        k = v.select(goal % c.copies, goal, distance)
                        t = v.instant(k)
                        self.assertGreater(t, v.time)
                        self.assertEqual(t % 7, c.tick % 7)
                        self.assertEqual((38+40*t-distance) % 143, goal)
                        self.assertEqual(t % (1 << 20), 1+v.shift)
                        r = v.readout(goal % c.copies, goal, distance)
                        t = v.instant(r)
                        first = t-distance+(1 if v.vertical else -2)
                        self.assertEqual((38+first+39*t) % 143, goal)

    def test_preview_raw(self):
        # Replay the short Beam hypothesis directly. On a low the west
        # bits at the actual read need not match the calibration.
        c = list(windows("001", "10", 18))[-1]
        for m in range(4):
            v = Preview(c, bool(m&1), bool(m&2))
            for bit in (0, 1):
                for u in ([m] if bit else range(4)):
                    prefix = f"{u:02b}"+str(bit)
                    rows = list(Row(prefix, -2, left="101").cone(-2, 10, 10))
                    j = v.shift
                    if v.vertical:
                        packet = [rows[j+i][j+3] for i in range(4)]
                    else:
                        packet = [rows[j][j+i] for i in range(4)]
                    bend = [rows[j+i][j+3+(i == 3)] for i in range(4)]
                    self.assertEqual(packet == [0, 1, 1, 0], bool(bit))
                    self.assertEqual(bend == [0, 1, 1, 0], bool(bit))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            next(windows("001", "1", 5, lambda i: -1))
        c = next(windows("001", "1", 5))
        with self.assertRaises(ValueError):
            c.site(1, 2)
        with self.assertRaises(ValueError):
            c.select(1, 25, 0)
